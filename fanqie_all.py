#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
番茄小说下载器（单文件版）
================================================================================
纯 Python 标准库实现，零第三方依赖。运行：python fanqie_all.py

■ 整体链路（每一步都是逆向出来的，缺一不可）
--------------------------------------------------------------------------------
  ① 设备注册   把「设备画像」用 tt_encrypt 加密成二进制包体，POST 给
               log5-applog-lq.fqnovel.com，换回 device_id / install_id
               —— 注意：注册这一步【不需要签名】，只要包体格式对

  ② 密钥协商   POST /reading/crypt/registerkey，用固定密钥包裹 AES-CBC 请求体，
               换回「内容密钥」。密钥和设备绑定，一台设备一份，不能跨设备复用

  ③ 取正文     GET /reading/reader/full/v，必须带全套签名头
               （x-gorgon / x-helios / x-medusa / x-khronos / x-ss-stub ...）

  ④ 解密       base64 拆开 → 前 16 字节是 IV → AES-CBC 解密 → PKCS7 去填充
               → 若首两字节是 1f 8b 再 gunzip → HTML 转纯文本

■ 为什么要设备池
--------------------------------------------------------------------------------
  匿名设备请求十几次后会开始返回 200 空包（限流）。单设备成功率约 50%。
  设备池把「撞限流」变成「换一台继续」，实测可把成功率拉到接近 100%。

■ 断点续传
--------------------------------------------------------------------------------
  每下完一章立刻 append 到 store/<book_id>.jsonl，重跑时按 item_id 跳过已完成
  的章节；最终 TXT 严格按目录顺序重新拼装，不依赖下载顺序。

■ 文件产物
--------------------------------------------------------------------------------
  devices.json          设备池（含各自的密钥缓存）
  store/<book_id>.jsonl 章节正文缓存（断点依据）
  D:\小说              成品输出目录（OUTPUT_DIR，可修改）
  <书名>_<book_id>.txt  成品文件名
================================================================================
"""

import base64          # base64 编解码：正文/密钥都是 base64 包装
import gzip            # gzip：注册包体压缩、正文可能二段压缩
import hashlib         # md5/sha512：X-SS-STUB、tt_encrypt 摘要、SM3 的对照
import html            # HTML 实体反转义
import json            # 接口全部是 JSON
import os              # 路径拼接
import re              # 正文清洗、书籍页标题解析
import ssl             # HTTPS 上下文
import struct          # 签名里的 32 位打包（大端/小端）
import sys             # argv、stdout
import tempfile        # 容器里脚本目录不可写时退回临时目录
import time            # 时间戳（x-khronos / x-ss-req-ticket 全靠它）
import urllib.error    # HTTP 异常
import urllib.request  # HTTP 请求（只用标准库，不依赖 requests）
import uuid            # 设备身份（cdid/openudid/clientudid）



# ==========================================================================
#  PART 1  加密层    （原 fanqie_crypto.py）
# ==========================================================================
#     纯 Python 实现的密码学原语，已用官方向量校验（FIPS-197 / NIST）：
#       · AES-128/256    加解密都要，注册与正文都会用到
#       · CBC + PKCS7    番茄用的是 CBC，不是 GCM（踩过坑）
#       · tt_encrypt()   设备注册的包体加密，格式：
#                        MAGIC(6) ‖ PREFIX(32) ‖ AES-128-CBC(SHA512(明文) ‖ 明文)
#                        密钥由 SHA512(PREFIX) 与固定常量再哈希派生

# ---------------- GF(2^8) / S盒 ----------------

def _mul8(a, b):
    p = 0
    for _ in range(8):
        if b & 1:
            p ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return p


def _build_boxes():
    sbox = [0] * 256
    inv = [0] * 256
    for x in range(256):
        r = 0
        if x:
            for y in range(1, 256):
                if _mul8(x, y) == 1:
                    r = y
                    break
        s = r
        res = s
        for _ in range(4):
            s = ((s << 1) | (s >> 7)) & 0xFF
            res ^= s
        sbox[x] = res ^ 0x63
    for i, v in enumerate(sbox):
        inv[v] = i
    return sbox, inv


SBOX, INV_SBOX = _build_boxes()


class AES:
    """通用 AES，支持 128/192/256 位密钥，可加可解。"""

    def __init__(self, key):
        n = len(key)
        if n not in (16, 24, 32):
            raise ValueError("AES 密钥必须是 16/24/32 字节，收到 %d" % n)
        self.nk = n // 4
        self.nr = self.nk + 6
        self.rk = self._expand(key)

    def _expand(self, key):
        nk, nr = self.nk, self.nr
        w = [list(key[4 * i:4 * i + 4]) for i in range(nk)]
        rcon = 1
        for i in range(nk, 4 * (nr + 1)):
            t = list(w[i - 1])
            if i % nk == 0:
                t = t[1:] + t[:1]
                t = [SBOX[b] for b in t]
                t[0] ^= rcon
                rcon = _mul8(rcon, 2)
            elif nk > 6 and i % nk == 4:
                t = [SBOX[b] for b in t]
            w.append([w[i - nk][j] ^ t[j] for j in range(4)])
        flat = []
        for word in w:
            flat.extend(word)
        return flat

    def _add_rk(self, s, rnd):
        base = 16 * rnd
        for c in range(4):
            for r in range(4):
                s[r][c] ^= self.rk[base + 4 * c + r]

    def encrypt_block(self, block):
        s = [[block[4 * c + r] for c in range(4)] for r in range(4)]
        self._add_rk(s, 0)
        for rnd in range(1, self.nr):
            self._sub(s)
            self._shift(s)
            self._mix(s)
            self._add_rk(s, rnd)
        self._sub(s)
        self._shift(s)
        self._add_rk(s, self.nr)
        return bytes(s[r][c] for c in range(4) for r in range(4))

    def decrypt_block(self, block):
        s = [[block[4 * c + r] for c in range(4)] for r in range(4)]
        self._add_rk(s, self.nr)
        for rnd in range(self.nr - 1, 0, -1):
            self._inv_shift(s)
            self._inv_sub(s)
            self._add_rk(s, rnd)
            self._inv_mix(s)
        self._inv_shift(s)
        self._inv_sub(s)
        self._add_rk(s, 0)
        return bytes(s[r][c] for c in range(4) for r in range(4))

    @staticmethod
    def _sub(s):
        for r in range(4):
            for c in range(4):
                s[r][c] = SBOX[s[r][c]]

    @staticmethod
    def _inv_sub(s):
        for r in range(4):
            for c in range(4):
                s[r][c] = INV_SBOX[s[r][c]]

    @staticmethod
    def _shift(s):
        for r in range(1, 4):
            s[r] = s[r][r:] + s[r][:r]

    @staticmethod
    def _inv_shift(s):
        for r in range(1, 4):
            s[r] = s[r][-r:] + s[r][:-r]

    @staticmethod
    def _mix(s):
        for c in range(4):
            a0, a1, a2, a3 = s[0][c], s[1][c], s[2][c], s[3][c]
            s[0][c] = _mul8(a0, 2) ^ _mul8(a1, 3) ^ a2 ^ a3
            s[1][c] = a0 ^ _mul8(a1, 2) ^ _mul8(a2, 3) ^ a3
            s[2][c] = a0 ^ a1 ^ _mul8(a2, 2) ^ _mul8(a3, 3)
            s[3][c] = _mul8(a0, 3) ^ a1 ^ a2 ^ _mul8(a3, 2)

    @staticmethod
    def _inv_mix(s):
        for c in range(4):
            a0, a1, a2, a3 = s[0][c], s[1][c], s[2][c], s[3][c]
            s[0][c] = _mul8(a0, 14) ^ _mul8(a1, 11) ^ _mul8(a2, 13) ^ _mul8(a3, 9)
            s[1][c] = _mul8(a0, 9) ^ _mul8(a1, 14) ^ _mul8(a2, 11) ^ _mul8(a3, 13)
            s[2][c] = _mul8(a0, 13) ^ _mul8(a1, 9) ^ _mul8(a2, 14) ^ _mul8(a3, 11)
            s[3][c] = _mul8(a0, 11) ^ _mul8(a1, 13) ^ _mul8(a2, 9) ^ _mul8(a3, 14)


# ---------------- CBC + PKCS7 ----------------

def pkcs7_pad(data, block=16):
    n = block - (len(data) % block)
    return data + bytes([n]) * n


def pkcs7_unpad(data, block=16):
    if not data:
        return data
    n = data[-1]
    if 1 <= n <= block and data[-n:] == bytes([n]) * n:
        return data[:-n]
    return data


def cbc_encrypt(plain, key, iv, pad=True):
    if pad:
        plain = pkcs7_pad(plain)
    aes = AES(key)
    out = bytearray()
    prev = iv
    for i in range(0, len(plain), 16):
        blk = bytes(a ^ b for a, b in zip(plain[i:i + 16], prev))
        prev = aes.encrypt_block(blk)
        out.extend(prev)
    return bytes(out)


def cbc_decrypt(ct, key, iv, unpad=True):
    aes = AES(key)
    out = bytearray()
    prev = iv
    for i in range(0, len(ct), 16):
        blk = ct[i:i + 16]
        dec = aes.decrypt_block(blk)
        out.extend(bytes(a ^ b for a, b in zip(dec, prev)))
        prev = blk
    return pkcs7_unpad(bytes(out)) if unpad else bytes(out)


# ---------------- tt-data 包体 ----------------

TT_CONST = bytes.fromhex(
    "4dd4c2e6b83162090e52b3c7a6733ba41cb2462b829ab58a196b39db57177524"
    "f49baf7f08e8d68d26a72e37c1a95a2f1f05a51892aef2949732b62a38aadd58")
TT_PREFIX = bytes.fromhex(
    "3176c9b6d71579d7e82179c9e7cbde787b54d541bad3b15f2e8fed92293fa25a")
TT_MAGIC = bytes([0x74, 0x63, 0x05, 0x10, 0x00, 0x00])


def tt_encrypt(data):
    """Magic(6) || Prefix(32) || AES-128-CBC( SHA512(data) || data )"""
    prefix_hash = hashlib.sha512(TT_PREFIX).digest()
    key_iv = hashlib.sha512(prefix_hash + TT_CONST).digest()
    key, iv = key_iv[:16], key_iv[16:32]
    plain = hashlib.sha512(data).digest() + data
    return TT_MAGIC + TT_PREFIX + cbc_encrypt(plain, key, iv, pad=True)


# ==========================================================================
#  PART 2  签名层    （原 sign.py）
# ==========================================================================
#     请求防伪签名的移植（原仓库为 JavaScript，此处逐字节对齐）。
#       · SM3            国密摘要，用于分支搜索与部分签名
#       · x-gorgon       基于 query 与 body 的摘要 + 时间戳混算
#       · x-helios       query 参数指纹
#       · x-medusa       内置一套自定义 AES + protobuf 序列化
#       · f13/branchOf   0~31 次分支搜索，凑出满足条件的签名变体
#       · x-argus / x-ladon  看似复杂，其实只是时间戳的 base64
#     注意：本段有一份独立的 SBOX（TEA 风格表），与加密层的 S-box 不同，
#           已重命名为 MEDUSA_SBOX 以免覆盖。

MASK32 = 0xFFFFFFFF
MASK64 = 0xFFFFFFFFFFFFFFFF

# ---------------------------------------------------------------------------
# 常量（来自 App 内置，见 ref/const.js）
# ---------------------------------------------------------------------------
GORGON_SDK_VERSION = 67503104           # 0x04060100
APP_ID = "1967"
CHANNEL_ID = "1588093228"

MEDUSA_SIGN_KEY = bytes.fromhex(
    "8ebdfa3806ecc5cee79423e6029ed82540bc2218bb7eaef71cb691f7aa8aa2f5")
MEDUSA_AES_KEY = bytes.fromhex("f1593376766ea98d34f31b057a9d5be4")
MEDUSA_AES_IV = bytes.fromhex("1fe109a4125283f418de9e051a969e12")

# 自定义 AES 的 4 张 S 盒（4*256 字节，Base64），与 ref/const.js 一致
MEDUSA_SBOX_B64 = (
    "+n0Ia5xZs0sEXznQOEqRmQBnpiCf9U2Ccybu3xhmgzOAAxn72f6uqqmwUsYL83klTni0NqxdGieeiNu9PGPsSRXBMB/cuFbUbM3KCUPINaPvHvSW0vwOcnuUhNHqRVpiAj/TEoE0K91+5ijypUYTATsh9mE3KSoN7Yyvv51cuyR2D3XkU4nhmI2xmmVwT1RMWKtub4sjxAcRDLrPoKSO2AU9FLLadMPX577Wf95IFj6FkKFVt3dCIsmGUC4X+WQxLJvxbRxEaOPpqJOXyzJX6+Vxaq3AzMfF/WAdoi1Hp+JRaV56zgpBtpWP97mH4DoGEIq1+FvV8LyS/3wvwugbQOwb2r26mJEMsiuDQTRn+wrYdrVGBVlhI3WQhyrjUBVMrLF5667llUcEaPCGPVGLD8qO5LlO8hKCvA7V9+8oJc9bXelqVQLhM76T5/WtnT45JKji+hdX0HoNCDDWuKON/QeaxB5uImSX0h2wv0VmP2zd2yeApxHcpsVS+MC2yFwAc2B7oBkTqsk1SEvTpM2fmfMQREBUfin0Bh+iq6EvPPavhWI2IX9e3yAas7Tm/3KEj2UmlFp36kN4x0rMLBRrxuh0U/zUHM4xcAMYjJY4MonxOl/X+alpt2M3WMI7w3HLnpIBigtNiJu7T21v4P6lSd5WFgntnMEt7oF92XzRLkJbTcGmXepE/UVOG6E/0YnhfS+q26utWcuxzpooyeD2cDlK1/8w9d28VzsRjbLuALbmGlp8+d7EzS6Au7lMpZ+ECMZvQmzwJ+eLOpxR+2chdUExp8ogQyq3v9l68rX4jCwjg0+PYKAEEzcU4wHFY2ZcdIHfWL1okD3SszT0GZMyKdZJrg1L2AeerB4tC0C4crp2EHGo5FYdSP7lwkeR2ocmnR+Ia8CYviUJlzOjhRZef9xuVOn3qcjow3fQgivsAmKKkg4+sA8F8/GWeDiGNhg8JM8KtFPMYWWkx5TVFX5t73kiNRJqjlIGVXtGZFCV4gzt0xcDopuZ6xz8r9Rzafpf9ywev8jh8592gHFIqpStZPuJxmDDMrNN0uBE3V+oscdoIzTJbRJ/t+sVvqnReJOgDJKk10fjisJwqyZBmnmn2BSFj8BvVtCMEbkuPOKdzw7eA11GPs04Qw8zWtkaZWwiO/wwpojqN6K0jY5RnNZA7vn4hPSul+nKCkVnVwQvg1zVxcSCtqORmB9KrJaBbssbCQivGJVJfVTt+hYxOtq4ZvWl8f4QAQZ0zGPffCgl9s6yT4vlvIdpu4YhBwA25wtQWZsc6GJYGWHyvSdeuh3mmUI9DSq13Fsp8C1MU3tqc04/df9LoTUXVXI5INOw/e8C7Hd+5CvbkMEFnnrUUmskEw==")
MEDUSA_SBOX = base64.b64decode(MEDUSA_SBOX_B64)

BRANCH2_ORDERS_HEX = (
    "0f0704000908030a060b050d0e010c020f05080c0009020103070e060b0a0d04060500070c000a04080f010b0d09020e060b02050403080101070a000d0c090e0d070e0f0b0208030c0509010004060a0d0902060f0b0a040807000c0503010e0c090f07060f030e020d0405010b0a000c050a090e0802040407030f01060b000b0f0408020a0700090d06010e03050c0b060a0508020c03070f0e090d0001040906080f050800040a0b030d01020c0e090d0c0604070a03030f00080105020e01000d0f090a0b0e0402080703060c0501080a0c0f0905060b000304020e070d04080f000c0f0e0d0a01060207090503040205080d0b0a0606000e0f070c09030a08040f000b01060d0c0709030e05020a070b050f00020e0108030d0c0609040d070f08050f06040b0a0e0c090002030d0c020704010b0e0e08060f09050003")
BRANCH2_ORDERS = bytes.fromhex(BRANCH2_ORDERS_HEX)

BRANCH2_SV = [
    0xa7aefe20, 0x7149f1d6, 0x47e4ca07, 0xe9b58f67, 0x93b924de, 0xc614d0f5, 0x38afe0ef, 0xb2bbad73,
    0xe24444c3, 0x9d3aec9b, 0xdf7b37e4, 0xd8b16d40, 0xf8ac31b8, 0x76b9a90b, 0x31d833ee, 0x953fce64,
    0x353595a4, 0x4609c13b, 0x36925008, 0x8c6d0925, 0x5df5c177, 0x1cfbf52b, 0x8a4fa7f0, 0x114ca35e,
    0x8193f984, 0x7a7a8733, 0x316ab4d5, 0x3c20cfc9, 0xa6d84453, 0x3a18500c, 0x798ec47a, 0x97a76b28,
    0x66c4ff96, 0x51716443, 0x0dd2fc3b, 0xb5696da7, 0xbbeb3ac5, 0x5c53d204, 0xd32608ce, 0x7279b9ec,
    0xf4188ecf, 0xf7d793db, 0x332cc491, 0xab76ae15, 0x9bebe727, 0x18a01384, 0x5be9f8a7, 0x5f90a754,
    0x39b663c0, 0x36673c83, 0x7c92f514, 0x9d7d94d7, 0xe2e8d9aa, 0x5f7e9ea9, 0x7abd4551, 0x569e05da,
    0x40a25632, 0x3df5a9a5, 0xbab37d80, 0x454286dc, 0x3f5d4e78, 0x03d7b75d, 0xb1fe4af7, 0xa5ab26a3,
]

# f13 branch0 的表
BRANCH0_IV = [0xc4a78580, 0xb3c0fd39, 0xc58c5686, 0xc9aa3ba7, 0xf5a7adf2, 0x963c2ed1]
BRANCH0_TT = [
    0xebb64faf, 0x07aadcc2, 0xcf3187bf, 0xe01138ff, 0x6d0bfcff, 0x5a30a3be, 0xb41ad638, 0x34180eb8,
    0xf233eb6f, 0xb1a584cc, 0xccc30dc7, 0x47d1db51, 0xd55653de, 0x70a84fa1, 0x57473c12, 0xf76f0288,
    0x2c077f0a, 0xda0dcad0, 0xfbb86f6c, 0xfdc4cf00, 0x688a020d, 0xe676c6a6, 0x8cd6338b, 0x1a3c8d0e,
    0xcce8b06b, 0x6ad0ed0b, 0xa0522717, 0xdc71ac83, 0x2285db71, 0xd5b4dda6, 0x736f8650, 0x6560306c,
    0x617ce2a6, 0xe423417e, 0x0a40e143, 0x544e4032, 0x88dffb2a, 0x716c1ae0, 0x4c467a88, 0x05b23bb3,
    0xe1d0b866, 0xbaa3dcb8, 0xae3374d3, 0xc3381a50, 0x1702f75b, 0xfe6da368, 0xf0b4cf48, 0x4e0ffbb8,
    0x72aad10d, 0x26c53a3d, 0xf2bce0f6, 0xb4557581, 0x4a257fdd, 0x8c3182a2, 0xab0b3b86, 0x3d5dfb14,
    0x4f103634, 0xd37b52d7, 0x444eff16, 0xeb0a33d1, 0x6ca86f6e, 0x00284ba7, 0x08387cfa, 0x5fb37586,
]
BRANCH0_INIT = [
    0x7aba4fc8, 0x67166507, 0x6403fa00, 0x340f512f,
    984304912, 3005047866, 2874125293, 2152413264,
]
BRANCH0_ROUNDS = [
    [101, 5, 7, 6, 3, 2, 1, 0, 5, 4, 3],
    [96, 0, 6, 7, 5, 3, 2, 1, 5, 4, 4],
    [96, 7, 6, 2, 1, 4, 0, 5, 4, 3, 5],
    [99, 3, 6, 2, 4, 5, 1, 0, 0, 7, 6],
    [96, 0, 5, 6, 7, 3, 1, 2, 5, 4, 4],
    [100, 2, 0, 3, 5, 4, 6, 7, 2, 1, 5],
]


# ---------------------------------------------------------------------------
# 32/64 位基础运算（对应 ref/sign-prim.js）
# ---------------------------------------------------------------------------

def u32(v):
    return v & MASK32


def rol32(v, n):
    n &= 31
    v &= MASK32
    if n == 0:
        return v
    return ((v << n) | (v >> (32 - n))) & MASK32


def ror32(v, n):
    n &= 31
    v &= MASK32
    if n == 0:
        return v
    return ((v >> n) | (v << (32 - n))) & MASK32


def ror64(v, n):
    v &= MASK64
    n &= 63
    if n == 0:
        return v
    return ((v >> n) | (v << (64 - n))) & MASK64


def add64(a, b):
    return (a + b) & MASK64


def bit_reverse(v):
    r = 0
    for i in range(8):
        r = ((r << 1) | ((v >> i) & 1)) & 0xFF
    return r


def le32(v):
    return struct.pack("<I", v & MASK32)


def be32(v):
    return struct.pack(">I", v & MASK32)


def le64(v):
    return struct.pack("<Q", v & MASK64)


def md5_raw(data):
    return hashlib.md5(data).digest()


def get_iv(iv, data):
    value = iv & MASK32
    for i, b in enumerate(data):
        if (i & 1) == 0:
            value = ((value >> 4) ^ value ^ ((value << 6) & MASK32) ^ b) & MASK32
        else:
            inner = ((value >> 7) ^ value ^ (b | ((value << 12) & MASK32))) & MASK32
            value = (~inner) & MASK32
    return value


def sum_md5(data):
    check = 0x20220420
    for i in range(12):
        if (i & 1) == 0:
            temp = ((check >> 3) ^ check) & MASK32
            check = (data[i] ^ ((check << 7) & MASK32)) & MASK32
        else:
            temp = ((check >> 5) ^ check) & MASK32
            check = (~(data[i] | ((check << 11) & MASK32))) & MASK32
        check = (check ^ temp) & MASK32
    return ((check | 4) ^ 0x01000000) & MASK32


# ---------------------------------------------------------------------------
# SM3
# ---------------------------------------------------------------------------

def _sm3_ff(j, x, y, z):
    if j < 16:
        return (x ^ y ^ z) & MASK32
    return ((x & y) | (x & z) | (y & z)) & MASK32


def _sm3_gg(j, x, y, z):
    if j < 16:
        return (x ^ y ^ z) & MASK32
    return ((x & y) | ((~x & MASK32) & z)) & MASK32


def _sm3_p0(x):
    return (x ^ rol32(x, 9) ^ rol32(x, 17)) & MASK32


def _sm3_p1(x):
    return (x ^ rol32(x, 15) ^ rol32(x, 23)) & MASK32


def sm3(msg):
    """国密 SM3，返回 32 字节摘要。"""
    h = [0x7380166F, 0x4914B2B9, 0x172442D7, 0xDA8A0600,
         0xA96F30BC, 0x163138AA, 0xE38DEE4D, 0xB0FB0E4E]
    data = bytearray(msg)
    bit_len = len(data) * 8
    data.append(0x80)
    while (len(data) + 8) % 64 != 0:
        data.append(0)
    data += struct.pack(">Q", bit_len)

    w = [0] * 68
    wp = [0] * 64
    for off in range(0, len(data), 64):
        block = data[off:off + 64]
        for i in range(16):
            w[i] = struct.unpack(">I", block[i * 4:i * 4 + 4])[0]
        for j in range(16, 68):
            x = (w[j - 16] ^ w[j - 9] ^ rol32(w[j - 3], 15)) & MASK32
            w[j] = (_sm3_p1(x) ^ rol32(w[j - 13], 7) ^ w[j - 6]) & MASK32
        for j in range(64):
            wp[j] = (w[j] ^ w[j + 4]) & MASK32

        a, b, c, d, e, f, g, hh = h
        for j in range(64):
            tj = 0x79CC4519 if j < 16 else 0x7A879D8A
            ss1 = rol32((rol32(a, 12) + e + rol32(tj, j)) & MASK32, 7)
            ss2 = (ss1 ^ rol32(a, 12)) & MASK32
            tt1 = (_sm3_ff(j, a, b, c) + d + ss2 + wp[j]) & MASK32
            tt2 = (_sm3_gg(j, e, f, g) + hh + ss1 + w[j]) & MASK32
            d, c, b, a = c, rol32(b, 9), a, tt1
            hh, g, f, e = g, rol32(f, 19), e, _sm3_p0(tt2)
        h = [h[i] ^ v for i, v in enumerate((a, b, c, d, e, f, g, hh))]

    return b"".join(struct.pack(">I", v & MASK32) for v in h)


# ---------------------------------------------------------------------------
# URL 编码（严格照抄 ref/sign-request.js encodeComponent）
# ---------------------------------------------------------------------------

_UNRESERVED = "-_.!~*'()"


def encode_component(value):
    raw = str(value).encode("utf-8")
    out = []
    for c in raw:
        if (0x41 <= c <= 0x5A) or (0x61 <= c <= 0x7A) or (0x30 <= c <= 0x39):
            out.append(chr(c))
        elif chr(c) in _UNRESERVED:
            out.append(chr(c))
        else:
            out.append("%%%02X" % c)
    return "".join(out)


def encode_query(pairs):
    return "&".join(encode_component(k) + "=" + encode_component(v) for k, v in pairs)


# ---------------------------------------------------------------------------
# 熵（随机数）
# ---------------------------------------------------------------------------

def draw_entropy(now_millis):
    buf = os.urandom(16)
    n = int.from_bytes(buf[0:8], "little")
    return {
        "EnvLaunch": 100 + (n % 21),
        "EnvPID": 10001 + (int.from_bytes(buf[8:10], "little") % 2000),
        "NowSecs": int(now_millis) // 1000,
        "MessageRandom": int.from_bytes(buf[0:4], "little"),
        "Random": int.from_bytes(buf[4:8], "little"),
        "PackedRandom": int.from_bytes(buf[8:12], "little"),
        "GorgonRandom": int.from_bytes(buf[12:14], "little"),
        "HeliosRandom": int.from_bytes(buf[12:16], "little"),
    }


def _copy_entropy(entropy, now_millis):
    if entropy is None:
        return draw_entropy(now_millis)
    keys = ("EnvLaunch", "EnvPID", "NowSecs", "MessageRandom", "Random",
            "PackedRandom", "GorgonRandom", "HeliosRandom")
    return {k: (entropy.get(k) or 0) for k in keys}


# ---------------------------------------------------------------------------
# x-gorgon（ref/sign-gorgon.js）
# ---------------------------------------------------------------------------

def _rc4_gorgon(data, key):
    s = list(range(256))
    j = 0
    # 注意：这是 App 里的变体，只做 s[i]=s[j]，不是标准 RC4 的交换
    for i in range(256):
        j = (j + s[i] + key[i % len(key)]) & 255
        s[i] = s[j]

    out = bytearray(len(data))
    i = 0
    j = 0
    for n in range(len(data)):
        i += 1
        x = s[i & 255]
        j = (j + x) & 255  # JS 里 j 未取模但 s[j&255]，这里保持等价的低位
        y = s[j & 255]
        s[i & 255] = y
        out[n] = data[n] ^ s[(y + y) & 255]
    return out


def x_gorgon(query, body, has_body, khronos, rand):
    query_md5 = md5_raw(query.encode("utf-8"))
    body_md5 = md5_raw(body) if has_body else bytes(16)
    payload = (query_md5[:4] + body_md5[:4] + b"\x00\x00\x00\x00"
               + le32(GORGON_SDK_VERSION) + be32(khronos))
    r = rand & MASK32
    key = bytes([0x4A, 0x40, 0x16, (r >> 8) & 255, 0x47, 0x6C, 0x01, r & 255])
    out = _rc4_gorgon(payload, key)
    n = len(out)
    for i in range(n):
        value = out[i]
        swapped = ((value >> 4) | (value << 4)) & 0xFF
        nxt = out[i + 1] if i + 1 < n else out[0]
        out[i] = (~(bit_reverse(nxt ^ swapped) ^ 20)) & 0xFF
    result = bytes([0x84, 0x04, r & 255, (r >> 8) & 255, 0x40, 0x01]) + bytes(out)
    return result.hex()


# ---------------------------------------------------------------------------
# x-helios（ref/sign-helios.js）
# ---------------------------------------------------------------------------

def _diffuse(words):
    table = [words[0]]
    b0 = words[0]
    b8 = words[1]
    queue = list(words[2:])
    for i in range(34):
        x8 = (add64(ror64(b8, 8), b0) ^ i) & MASK64
        queue.append(x8)
        x8 = (x8 ^ ror64(b0, 61)) & MASK64
        table.append(x8)
        b0 = x8
        b8 = queue.pop(0)
    return table


def _helios_pad(khronos):
    text = ("%d-%s-%s" % (khronos & MASK32, CHANNEL_ID, APP_ID)).encode("utf-8")
    fill = 16 - (len(text) % 16)
    size = ((len(text) + 1 + 15) // 16) * 16
    out = bytearray([fill]) * size
    out[:len(text)] = text
    return bytes(out)


def assemble_helios(khronos, rand):
    r = rand & MASK32
    seed = le32(r) + APP_ID.encode("utf-8")
    digest = md5_raw(seed)
    ascii_hex = digest.hex().encode("latin-1")  # 32 个 ascii 字符
    words = [int.from_bytes(ascii_hex[i * 8:i * 8 + 8], "little") for i in range(4)]
    table = _diffuse(words)
    padded = _helios_pad(khronos)
    blocks = []
    for off in range(0, len(padded), 16):
        a = int.from_bytes(padded[off:off + 8], "little")
        b = int.from_bytes(padded[off + 8:off + 16], "little")
        for t in table[:34]:
            b = (t ^ add64(a, ror64(b, 8))) & MASK64
            a = (b ^ ror64(a, 61)) & MASK64
        blocks.append(struct.pack("<Q", a) + struct.pack("<Q", b))
    return base64.b64encode(le32(r) + b"".join(blocks)).decode("ascii")


# ---------------------------------------------------------------------------
# protobuf 编码（ref/proto.js）
# ---------------------------------------------------------------------------

def _varint(value):
    v = int(value) & MASK64
    out = bytearray()
    while v > 127:
        out.append((v & 127) | 128)
        v >>= 7
    out.append(v)
    return bytes(out)


def _proto_key(tag, wire):
    return _varint((tag << 3) | wire)


def proto_bytes(tag, body):
    if body is None or len(body) == 0:
        return b""
    return _proto_key(tag, 2) + _varint(len(body)) + bytes(body)


def proto_string(tag, s):
    return proto_bytes(tag, s.encode("utf-8"))


def _zigzag(value):
    v = int(value)
    left = (v << 1) & MASK64
    sign = MASK64 if v < 0 else 0
    return left ^ sign


def proto_sint(tag, value):
    return _proto_key(tag, 0) + _varint(_zigzag(value))


def proto_float(tag, value):
    return _proto_key(tag, 5) + struct.pack("<f", value)


# ---------------------------------------------------------------------------
# 自定义 AES（ref/aes.js，用于 medusa）
# ---------------------------------------------------------------------------

_AES_CON2 = [
    [1, 0, 2, 3],
    [2, 0, 3, 1],
    [0, 1, 3, 2],
    [1, 0, 2, 3],
]

_AES_ORDER = [
    [0, 9, 14, 11, 4, 13, 2, 7, 8, 1, 6, 15, 12, 5, 10, 3],
    [0, 9, 14, 15, 4, 13, 2, 7, 8, 1, 6, 3, 12, 5, 10, 11],
    [0, 9, 14, 7, 4, 13, 2, 11, 8, 1, 6, 3, 12, 5, 10, 15],
    [0, 9, 14, 11, 4, 13, 2, 7, 8, 1, 6, 15, 12, 5, 10, 3],
]

_AES_INIT_WORD = [0xCA025DDC, 0x823DC546, 0xC9420583, 0xC298225F]


def _xor_bytes(a, b):
    return bytes(a[i] ^ b[i % len(b)] for i in range(len(a)))


def _expand_aes(key, word):
    init = _AES_INIT_WORD[word]
    box = MEDUSA_SBOX[word * 256:(word + 1) * 256]
    initial = le32(init) * 4
    expanded = bytearray(48)
    for i in range(16):
        expanded[i] = initial[i] ^ key[i]
    rounds = 8
    for i in range(4, 12):
        at = 4 * (i - 1)
        a, b, c, d = expanded[at], expanded[at + 1], expanded[at + 2], expanded[at + 3]
        if (i & 3) == 0:
            t = ((init >> (rounds & 24)) ^ box[b]) & 255
            b = box[c]
            c = box[d]
            d = box[a]
            a = t
        rounds = (rounds + 2) & MASK32
        expanded[at + 4] = a ^ expanded[at - 12]
        expanded[at + 5] = b ^ expanded[at - 11]
        expanded[at + 6] = c ^ expanded[at - 10]
        expanded[at + 7] = d ^ expanded[at - 9]
    return [[expanded[i * 4], expanded[i * 4 + 1], expanded[i * 4 + 2], expanded[i * 4 + 3]]
            for i in range(12)]


def _add_con(state, keys, con2):
    for i in range(4):
        for j in range(4):
            state[i][j] ^= keys[i][con2[j]]


def _aes_sub(box, state, con2):
    for i in range(4):
        for j in range(4):
            state[i][j] = box[state[i][j]]
    old = [row[:] for row in state]
    for i in range(4):
        state[i] = old[con2[i]][:]


def _aes_shift(order, state):
    flat = [state[i][j] for i in range(4) for j in range(4)]
    for i in range(16):
        state[i // 4][i % 4] = flat[order[i]]


def _aes_shift_con(state, con2):
    old = [row[:] for row in state]
    for i in range(4):
        for j in range(4):
            state[i][j] = old[i][con2[j]]


def _xt(x):
    v = (x << 1) & 0xFF
    if x & 128:
        v ^= 0x1B
    return v


def _mix_columns(state):
    for i in range(4):
        t = state[0][i] ^ state[1][i] ^ state[2][i] ^ state[3][i]
        u = state[0][i]
        state[0][i] ^= t ^ _xt(state[0][i] ^ state[1][i])
        state[1][i] ^= t ^ _xt(state[1][i] ^ state[2][i])
        state[2][i] ^= t ^ _xt(state[2][i] ^ state[3][i])
        state[3][i] ^= t ^ _xt(state[3][i] ^ u)


def _aes_block(box, con2, order, keys, value):
    state = [[value[i * 4 + j] for j in range(4)] for i in range(4)]
    _add_con(state, keys[0:4], con2)
    for i in (1, 2):
        _aes_sub(box, state, con2)
        _aes_shift(order, state)
        if i == 1:
            _aes_shift_con(state, con2)
            _mix_columns(state)
        _add_con(state, keys[i * 4:i * 4 + 4], con2)
    for i in range(4):
        for j in range(4):
            state[i][j] ^= keys[4 + i][j]
    return bytes(state[i][j] for i in range(4) for j in range(4))


def _aes_encrypt(data, iv, khronos):
    source = bytearray(data)
    plaintext = bytearray(32)
    for i in range(31):
        at = i * 8
        n0 = (source[at] >> 4) & 2
        n1 = n0 | (source[at + 1] & 64)
        n2 = n1 | ((source[at + 2] >> 2) & 1)
        n3 = n2 | (((source[at + 3] << 3) & 0xFF) & 128)
        n4 = n3 | ((source[at + 4] >> 1) & 4)
        n5 = n4 | (((source[at + 5] << 3) & 0xFF) & 16)
        n6 = n5 | (((source[at + 6] << 5) & 0xFF) & 32)
        plaintext[i] = (n6 | ((source[at + 7] >> 4) & 8)) & 0xFF
    plaintext[31] = 1

    word = khronos & 3
    box = MEDUSA_SBOX[word * 256:(word + 1) * 256]
    con2 = _AES_CON2[word]
    order = _AES_ORDER[word]
    keys = _expand_aes(MEDUSA_AES_KEY, word)

    previous = bytes(iv)
    blocks = []
    for off in (0, 16):
        value = _aes_block(box, con2, order, keys,
                           _xor_bytes(plaintext[off:off + 16], previous))
        blocks.append(value)
        previous = value
    block_bytes = b"".join(blocks)

    out = source
    for i in range(31):
        at = i * 8
        k = block_bytes[i]
        out[at] = (out[at] & 0xDF) | ((k << 4) & 32)
        out[at + 1] = (out[at + 1] & 0xBF) | (k & 64)
        out[at + 2] = (out[at + 2] & 0xFB) | ((k << 2) & 4)
        out[at + 3] = (out[at + 3] & 0xEF) | ((k >> 3) & 16)
        out[at + 4] = (out[at + 4] & 0xF7) | (((k + k) & 0xFF) & 8)
        out[at + 5] = (out[at + 5] & 0xFD) | ((k >> 3) & 2)
        out[at + 6] = (out[at + 6] & 0xFE) | ((k >> 5) & 1)
        out[at + 7] = (out[at + 7] & 0x7F) | ((k << 4) & 128)
    return bytes([block_bytes[31]]) + bytes(out)


def _encrypt_medusa(data, khronos):
    return _aes_encrypt(data, MEDUSA_AES_IV, khronos)


# ---------------------------------------------------------------------------
# f13 哈希（ref/sign-f13.js）
# ---------------------------------------------------------------------------

def branch_of(query, body_md5, ts):
    iv = get_iv(0x20230928, query)
    iv = get_iv(iv, body_md5)
    iv = get_iv(iv, ts)
    low = iv & 15
    return (low - (((low * 171) >> 9) * 3)) & MASK32


def _expand_words(data):
    di = []
    for off in range(0, len(data) - 3, 4):
        di.append(struct.unpack(">I", data[off:off + 4])[0])
    di0 = di[0]
    for i in range(112):
        di1 = di[i + 1]
        di14 = di[i + 14]
        r1 = (rol32(di1, 14) ^ rol32(di1, 25) ^ (di1 >> 3)) & MASK32
        r2 = (rol32(di14, 13) ^ rol32(di14, 15) ^ (di14 >> 10)) & MASK32
        di.append((di0 + di[i + 9] + r1 + r2) & MASK32)
        di0 = di1
    return di


def _mix_rounds(state, rounds, di, tt, iv_v1):
    for i in range(rounds[0]):
        base = (iv_v1 + i) & MASK32
        w = di[base & 127]
        n1 = (((state[rounds[3]] ^ state[rounds[4]]) & state[rounds[1]]) ^ state[rounds[3]]) & MASK32
        n2 = (rol32(state[rounds[1]], 26) ^ rol32(state[rounds[1]], 21)
              ^ rol32(state[rounds[1]], 7)) & MASK32
        n4 = (w + n1 + n2 + tt[base & 63] + state[rounds[5]]) & MASK32
        n5 = (rol32(state[rounds[2]], 30) ^ rol32(state[rounds[2]], 19)
              ^ rol32(state[rounds[2]], 10)) & MASK32
        n6 = ((state[rounds[2]] & state[rounds[6]])
              | ((state[rounds[2]] | state[rounds[6]]) & state[rounds[7]])) & MASK32
        n7 = (n5 + n6) & MASK32
        old = state[rounds[9]]
        last = state[-1]
        state = [last] + state[:-1]
        state[rounds[10]] = (n7 + n4) & MASK32
        state[rounds[8]] = (old + n4) & MASK32
    return state


def _branch0_f13(query_sm3, body_md5, ts, khronos, iv_v0):
    iv_v1 = BRANCH0_IV[min(iv_v0, len(BRANCH0_IV) - 1)]
    count_v1 = (iv_v1 + khronos + 1) & 255
    count_v2 = (iv_v1 + khronos) & MASK32
    tt = [ror32(v, count_v1) for v in BRANCH0_TT]
    n0 = (count_v2 + 2) & 7
    seed = [0xFA, 0x45, 0x61, 0xD7]
    pad = bytes(((s | (s << 8)) >> n0) & 255 for s in seed)
    data = query_sm3 + body_md5 + ts + pad + bytes.fromhex("00000000000001a0")

    di = _expand_words(data)
    init = [ror32(v, count_v2 & 31) for v in BRANCH0_INIT]
    d = _mix_rounds(init[:], BRANCH0_ROUNDS[iv_v0], di, tt, iv_v1)
    ret = bytearray(b"".join(struct.pack(">I", (d[i] + init[i]) & MASK32) for i in range(8)))
    for i in range(16):
        ret[i] ^= ret[16 + i]
    return bytes(ret[:16]) + le32(sum_md5(ret[:16]))


def _md5_v3_step(kind, a, b, c, d, m, shift, constant):
    if kind == 0:
        f = ((b & c) | ((~b & MASK32) & d)) & MASK32
    elif kind == 1:
        f = ((b & d) | (c & (~d & MASK32))) & MASK32
    elif kind == 2:
        f = (b ^ c ^ d) & MASK32
    else:
        f = (c ^ (b | (~d & MASK32))) & MASK32
    return (b + rol32((a + f + m + constant) & MASK32, shift)) & MASK32


def _md5_sum_v3(message, count_v2, orders, count_v1):
    sv = [ror32(v, count_v1) for v in BRANCH2_SV]
    start = [ror32(0x79E0F2FB, count_v2), ror32(0xC8B52570, count_v2),
             ror32(0xEBC2F8CD, count_v2), ror32(0x7C104D93, count_v2)]
    end_count = (count_v2 + 6) & 255
    end = [ror32(0x19BE4866, end_count), ror32(0xE85986B4, end_count),
           ror32(0xE19B326E, end_count), ror32(0x71D1D7D4, end_count)]
    m = [struct.unpack("<I", message[i * 4:i * 4 + 4])[0] for i in range(16)]
    a, b, c, d = start

    def run(kind, shifts, offset):
        nonlocal a, b, c, d
        for i in range(16):
            phase = i & 3
            w = m[orders[offset + i]]
            k = sv[offset + i]
            if phase == 0:
                a = _md5_v3_step(kind, a, b, c, d, w, shifts[i], k)
            elif phase == 1:
                d = _md5_v3_step(kind, d, a, b, c, w, shifts[i], k)
            elif phase == 2:
                c = _md5_v3_step(kind, c, d, a, b, w, shifts[i], k)
            else:
                b = _md5_v3_step(kind, b, c, d, a, w, shifts[i], k)

    run(0, [7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22], 0)
    run(1, [5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20], 16)
    run(2, [4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23], 32)
    run(3, [6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21], 48)

    words = (le32(((start[0] + a) & MASK32) ^ end[0])
             + le32(((start[1] + b) & MASK32) ^ end[1])
             + le32(((start[2] + c) & MASK32) ^ end[2])
             + le32(((start[3] + d) & MASK32) ^ end[3]))
    return words + le32(sum_md5(words))


def _branch2_f13(iv, query_sm3, body_md5, ts, khronos):
    v = (iv & 13) * 86
    iv_v0 = (((v >> 15) & 255) + ((v >> 8) & 255)) & MASK32
    n1s = [0x8980F29B, 0xEB549C7F, 0xB08726DB, 0xD40CB5E6, 0xE8F559E4]
    n1 = n1s[min(iv_v0, len(n1s) - 1)]
    count_v1 = (n1 + khronos + 1) & 255
    count_v2 = (n1 + khronos) & MASK32
    shift = (count_v2 + 5) & 7
    seed = [0x84, 0x96, 0x77, 0x9D, 0xD4, 0x15, 0x0B, 0xF8]
    pad = bytes(((s | (s << 8)) >> shift) & 255 for s in seed)
    data = query_sm3 + body_md5 + ts + pad + bytes.fromhex("a0010000")
    begin = iv_v0 << 6
    return _md5_sum_v3(data, count_v2, BRANCH2_ORDERS[begin:begin + 64], count_v1)


def hash_f13(query_sm3, body_md5, ts, khronos):
    iv = get_iv(0x20230928, query_sm3)
    iv = get_iv(iv, body_md5)
    iv = get_iv(iv, ts)
    low = iv & 15
    iv_v0 = (low * 171) >> 9
    branch = (low - iv_v0 * 3) & MASK32
    if branch == 2:
        return _branch2_f13(iv, query_sm3, body_md5, ts, khronos & MASK32)
    if branch != 0:
        summed = query_sm3 + body_md5
        return query_sm3[:16] + body_md5 + le32(sum_md5(summed))
    return _branch0_f13(query_sm3, body_md5, ts, khronos & MASK32, iv_v0)


# ---------------------------------------------------------------------------
# x-medusa（ref/sign-medusa.js）
# ---------------------------------------------------------------------------

def _xmxor(data, key):
    n = len(data)
    encoded = bytearray(n)
    for i in range(n):
        at = (i * 4) & 28
        d0 = key[at]
        d1 = key[at + 1]
        d2 = ((((data[i] << 4) | (data[i] >> 4)) & 0xFF) + d0) & 0xFF
        d2 = ((~d2) & 0xFF) ^ d1
        d2 = ((d2 << 3) | (d2 >> 5)) & 0xFF
        d2 = (d2 + d1) & 0xFF
        d2 ^= d0
        encoded[n - i - 1] = (~d2) & 0xFF
    last = encoded[n - 1] ^ encoded[n - 2]
    first = encoded[0]
    encoded[0] = ((~last) + first) & 0xFF
    encoded[1] = ((encoded[0] ^ encoded[n - 1] ^ 254) + encoded[1]) & 0xFF
    shifted = ((encoded[1] << 3) | (encoded[1] >> 5)) & 0xFF
    fix2 = ((last - first) ^ (shifted ^ 2)) & 0xFF
    encoded[2] = (encoded[2] + fix2) & 0xFF
    for i in range(n - 4):
        sh = ((encoded[i + 2] << 3) | (encoded[i + 2] >> 5)) & 0xFF
        temp = sh ^ encoded[i + 1] ^ ((i + 3) & 0xFF)
        encoded[i + 3] = ((~temp) + encoded[i + 3]) & 0xFF
    encoded[n - 1] ^= encoded[n - 2]
    s = 0
    for i in range(1, n):
        s = (s + encoded[i]) & MASK32
    encoded[0] = ((encoded[0] ^ encoded[1]) + (s & 0xFF)) & 0xFF
    return bytes(encoded)


def _key_hash(sign_key, rand):
    r = rand & MASK32
    h = sm3(sign_key + le32(r) + sign_key)
    d1 = (r >> 16) & 255
    d2 = ((d1 << 11) | (r >> 24)) & MASK32
    d2 = (d2 ^ (d1 >> 5)) & MASK32
    d2 = (d2 ^ d1) & MASK32
    d2 = (~d2) & MASK32
    return h, le32(d2)


def _device_proto(device_id):
    return b"".join([
        proto_sint(1, 1),
        proto_sint(2, 2),
        proto_string(3, APP_ID),
        proto_string(4, device_id),
        proto_string(5, "Ai6svO3PyrwDOUSmO6ZcResxu"),
        proto_string(6, "!noperm!"),
        proto_sint(7, -888888),
        proto_sint(8, -888888),
        proto_sint(9, 3),
        proto_sint(10, -888888),
        proto_string(11, "!notset!"),
        proto_string(12, "Asia/Shanghai,8"),
        proto_string(13, "zh_CN"),
        proto_sint(14, 4),
        proto_float(16, 255.24993896484375),
        proto_float(17, 35.58599090576172),
        proto_float(18, 3.467449188232422),
        proto_float(19, 3.467449188232422),
        proto_float(20, 255.1754913330078),
        proto_float(21, 42.17544174194336),
        proto_string(22, "16"),
        proto_sint(23, 41),
        proto_sint(24, 36),
        proto_sint(25, 1728388016635),
        proto_sint(26, 1728388016635),
        proto_sint(27, 1728388016635),
        proto_sint(28, 1728388016637),
        proto_sint(29, -1),
        proto_string(30, "25053RT47C"),
        proto_string(31, "Redmi"),
        proto_string(32, "25053RT47C"),
        proto_string(33, "25053RT47C"),
        proto_string(34, "Xiaomi"),
        proto_string(35, "Redmi"),
        proto_string(36, "Redmi"),
        proto_sint(38, 31),
    ])


def assemble_medusa(raw_url, body, has_body, khronos, device_id, version_name, entropy):
    body_md5 = md5_raw(body) if has_body else bytes(16)
    q = raw_url.find("?")
    query_raw = raw_url[q + 1:] if q >= 0 else ""
    query_sm3 = sm3(query_raw.encode("utf-8"))
    ts = le32(khronos)
    query_body_ts = hash_f13(query_sm3, body_md5, ts, khronos)
    check = (((query_sm3[0] & 63) << 14) | 0x18000001 | ((query_body_ts[0] & 63) << 8)) & MASK32

    nested = b"".join([
        proto_sint(1, 111),
        proto_sint(2, 10),
        proto_sint(3, 694367),
        proto_sint(5, 586952199),
    ])
    nested13 = b"".join([
        proto_sint(1, entropy["NowSecs"]),
        proto_sint(2, -2),
        proto_sint(4, 200),
    ])
    env = b"".join([
        proto_sint(1, entropy["EnvLaunch"]),
        proto_sint(2, 146331399),
        proto_sint(3, 146331396),
        proto_sint(5, 7),
        proto_string(6, "v04.06.04.03-bugfix"),
        proto_sint(7, entropy["EnvPID"]),
        proto_bytes(12, _device_proto(device_id)),
        proto_bytes(13, nested13),
        proto_string(14, version_name),
    ])
    query_hash = sm3(query_raw.encode("utf-8") + body_md5 + b"none")
    fixed1 = bytes.fromhex("f7e85ffad7d7dc3bd62ac87057cf6118")
    fixed2 = bytes.fromhex("4001000000000000")
    message = b"".join([
        proto_bytes(1, fixed1),
        proto_sint(2, 3),
        proto_sint(3, entropy["MessageRandom"] & MASK32),
        proto_string(4, APP_ID),
        proto_string(5, device_id),
        proto_string(6, CHANNEL_ID),
        proto_string(7, version_name),
        proto_string(8, "v04.06.04-ml-android"),
        proto_sint(9, 67503104),
        proto_bytes(10, fixed2),
        proto_sint(12, khronos & MASK32),
        proto_bytes(13, query_body_ts),
        proto_bytes(14, query_sm3[:6]),
        proto_bytes(15, nested),
        proto_string(16, "AXYQOS6n2m60x1fVZHIrH3iol"),
        proto_sint(17, khronos & MASK32),
        proto_bytes(19, query_hash),
        proto_string(20, "none"),
        proto_sint(21, 312),
        proto_bytes(23, env),
        proto_string(24, '{"cmr":16777216,"cmr2":16777216,"un_h":1879194040,"vpn":0,"kd":0,"fkd":3672518972,"pd":-1872573247,"dyn":"","do":0,"tk":true}'),
    ])

    h, seed = _key_hash(MEDUSA_SIGN_KEY, entropy["Random"] & MASK32)
    transformed = bytearray(fixed2 + _xmxor(message, h))
    transformed.reverse()
    for i in range(len(transformed)):
        transformed[i] ^= seed[3 - (i & 3)]

    packed = (bytes([0x35]) + le32(entropy["PackedRandom"] & MASK32) + le32(check)
              + bytes(transformed)
              + bytes([(entropy["Random"] >> 16) & 255, (entropy["Random"] >> 24) & 255]))
    encrypted = _encrypt_medusa(packed, khronos & MASK32)

    version = bytes.fromhex("03000000f7e85ffad7d7dc3bd62ac87057cf6118")
    prefix = bytearray(20)
    for i in range(5):
        v = struct.unpack("<I", version[i * 4:i * 4 + 4])[0]
        prefix[i * 4:i * 4 + 4] = le32((v ^ (khronos & MASK32)) & MASK32)
    out = (bytes(prefix)
           + bytes([entropy["Random"] & 255, (entropy["Random"] >> 8) & 255, 0, 1])
           + encrypted)
    return base64.b64encode(out).decode("ascii")


# ---------------------------------------------------------------------------
# signRequest（ref/sign-request.js）
# ---------------------------------------------------------------------------

def sign_request(path, pairs, now_millis, device_id, version_name, body=None, entropy=None):
    """
    等价于 JS signRequest：
      path        形如 /reading/reader/batch_full/v
      pairs       查询参数列表 [(k, v), ...]（顺序参与签名）
      now_millis  毫秒时间戳
      device_id   已注册设备号
      version_name App 版本号，如 6.1.7.32
      body        请求体 bytes；GET 传 None
    返回 (query_string, headers_dict)
    """
    ent = _copy_entropy(entropy, now_millis)
    has_body = body is not None
    body_md5 = md5_raw(body) if has_body else bytes(16)
    base = int(now_millis)

    query = ""
    ticket = 0
    khronos = 0
    # 0..31 的 SM3 分支搜索：branchOf 结果为 1 时顺延 1ms 重试
    for offset in range(32):
        ticket = base + offset
        khronos = (ticket // 1000) & MASK32
        with_ticket = [(k, v) for k, v in pairs]
        with_ticket.append(("ts", str(khronos)))
        with_ticket.append(("_rticket", str(ticket)))
        query = encode_query(with_ticket)
        digest = sm3(query.encode("utf-8"))
        if branch_of(digest, body_md5, le32(khronos)) != 1:
            break

    if ent["NowSecs"] == 0:
        ent["NowSecs"] = khronos

    raw_url = "https://reading.snssdk.com" + path + "?" + query

    headers = {
        "Accept": "application/json; charset=utf-8,application/x-protobuf",
        "x-xs-from-web": "0",
        "x-ss-req-ticket": str(ticket),
        "x-tt-request-tag": "t=0;n=0",
        "sdk-version": "2",
        "passport-sdk-version": "50561",
        "x-vc-bdturing-sdk-version": "3.7.2.cn",
        "x-khronos": str(khronos),
        "x-ladon": base64.b64encode(be32(khronos)).decode("ascii"),
        "x-argus": base64.b64encode(le32(khronos)).decode("ascii"),
        "x-gorgon": x_gorgon(query, body, has_body, khronos, ent["GorgonRandom"] & MASK32),
        "x-helios": assemble_helios(khronos, ent["HeliosRandom"] & MASK32),
        "x-medusa": assemble_medusa(raw_url, body, has_body, khronos,
                                    device_id, version_name, ent),
        "x-tt-dt": "",
    }
    if has_body:
        headers["Content-Type"] = "application/json; charset=UTF-8"
        headers["x-ss-stub"] = md5_raw(body).hex().upper()
    return query, headers


def sign_get(pairs, now_millis, device_id, version_name, entropy=None):
    return sign_request("/reading/bookapi/search/tab/v", pairs, now_millis,
                        device_id, version_name, None, entropy)


def sign_post(path, pairs, now_millis, device_id, version_name, body, entropy=None):
    return sign_request(path, pairs, now_millis, device_id, version_name, body, entropy)


# ==========================================================================
#  PART 3  接口层    （原 api.py）
# ==========================================================================
#     对外接口与解密。
#       · registerkey   用固定密钥 REGISTER_KEY 包裹请求体，换回内容密钥；
#                       请求内容编码了 device_id，所以密钥是「每设备一份」
#       · full          单章正文接口，必须带全套签名头
#       · 解密顺序      base64 → 前 16 字节是 IV → AES-CBC → PKCS7 去填充
#                       → 若首两字节 1f 8b 再 gunzip → HTML 转纯文本

HERE = os.path.dirname(os.path.abspath(__file__))


def _writable_dir():
    """选一个可写目录：优先脚本目录；容器里只读时退回系统临时目录。"""
    try:
        probe = os.path.join(HERE, ".write_test")
        with open(probe, "w", encoding="utf-8") as fh:
            fh.write("1")
        os.remove(probe)
        return HERE
    except OSError:
        return tempfile.gettempdir()


WORK_DIR = _writable_dir()
PROFILE = os.environ.get("FANQIE_PROFILE") or os.path.join(WORK_DIR, "profile.json")

# 设为 True 可关闭请求日志（交互式界面用）
QUIET = False

# ---- App 身份常量（ref/protocol-app.js / device.js）----
PKG = "com.dragon.read"
VERSION_NAME = "6.1.7.32"
VERSION_CODE = "61732"
AID = "1967"
APP_NAME = "novelapp"
DEVICE_PLATFORM = "android"
API_HOST = os.environ.get("FANQIE_API", "api5-normal-sinfonlinea.fqnovel.com")
READING_HOST = "reading.snssdk.com"
REGISTER_PATH = "/reading/crypt/registerkey"
BATCH_FULL_PATH = "/reading/reader/batch_full/v"
READER_FULL_PATH = "/reading/reader/full/v"

# 包裹「密钥注册」请求/响应的固定 AES-128 密钥（App 内置）
REGISTER_KEY = bytes.fromhex("ac25c67ddd8f38c1b37a2348828e222e")

DEVICE = {
    "brand": "Xiaomi",
    "model": "23127PN0CC",
    "osVersion": "14",
    "osApi": 34,
    "build": "UKQ1.230804.001",
    "resolution": "1200*2670",
    "dpi": 460,
    "channel": "xiaomi_1967_64",
}

CTX = ssl.create_default_context()
DROP = {s.strip().lower() for s in os.environ.get("FANQIE_DROP", "").split(",") if s.strip()}


def user_agent():
    d = DEVICE
    return (f"{PKG}/{VERSION_CODE} (Linux; U; Android {d['osVersion']}; zh_CN; "
            f"{d['model']}; Build/{d['build']}; "
            f"Cronet/TTNetVersion:8d40f833 2026-03-03 QuicVersion:21ac1950 2025-11-18)")


def load_profile():
    with open(PROFILE, "r", encoding="utf-8") as f:
        p = json.load(f)
    if not p.get("device_id") or not p.get("install_id"):
        raise RuntimeError("profile.json 缺少 device_id/install_id，请先运行 register.py")
    return p


def device_pairs(profile):
    """匿名设备查询参数，顺序参与签名（ref/protocol-query.js）。"""
    ident = profile["identity"]
    d = DEVICE
    return [
        ("iid", profile["install_id"]),
        ("device_id", profile["device_id"]),
        ("ac", "wifi"),
        ("channel", d["channel"]),
        ("aid", AID),
        ("app_name", APP_NAME),
        ("cdid", ident["cdid"]),
        ("version_code", VERSION_CODE),
        ("version_name", VERSION_NAME),
        ("device_platform", DEVICE_PLATFORM),
        ("os", "android"),
        ("ssmix", "a"),
        ("device_type", d["model"]),
        ("device_brand", d["brand"]),
        ("language", "zh"),
        ("os_api", str(d["osApi"])),
        ("os_version", d["osVersion"]),
        ("manifest_version_code", VERSION_CODE),
        ("resolution", d["resolution"]),
        ("dpi", str(d["dpi"])),
        ("update_version_code", VERSION_CODE),
        ("host_abi", "arm64-v8a"),
        ("dragon_device_type", "phone"),
        ("pv_player", VERSION_CODE),
        ("compliance_status", "0"),
        ("need_personal_recommend", "1"),
        ("player_so_load", "1"),
        ("is_android_pad_screen", "0"),
        ("openudid", ident["openudid"]),
    ]


def _cookie(profile):
    return f"store-region=; store-region-src=; install_id={profile['install_id']}; ttreq="


def _http(url, method="GET", headers=None, body=None, timeout=25):
    """返回 (status, headers_dict, raw_bytes)。urllib 不自动解压，这里手动处理。"""
    req = urllib.request.Request(url, data=body, headers=headers or {}, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=CTX) as r:
            raw = r.read()
            hdrs = {k.lower(): v for k, v in r.headers.items()}
            if hdrs.get("content-encoding", "").lower() == "gzip":
                raw = gzip.decompress(raw)
            return r.status, hdrs, raw
    except urllib.error.HTTPError as e:
        raw = e.read()
        if e.headers.get("Content-Encoding", "").lower() == "gzip":
            try:
                raw = gzip.decompress(raw)
            except Exception:
                pass
        return e.code, {k.lower(): v for k, v in e.headers.items()}, raw


def _send(path, pairs, profile, body=None, scheme_host=None, debug=True, extra_headers=None):
    """签名并发送一次请求。body 为 bytes 时是 POST。"""
    now_ms = int(time.time() * 1000)
    query, sig = sign_request(path, pairs, now_ms, profile["device_id"], VERSION_NAME, body)
    host = scheme_host or f"https://{API_HOST}"
    url = host + path + "?" + query

    headers = {
        "User-Agent": user_agent(),
        "x-ss-dp": AID,
        "lc": "101",
        "Cookie": _cookie(profile),
        "Accept-Encoding": "gzip",
    }
    for k, v in sig.items():
        if k.lower() in DROP:
            continue
        if v == "" or v is None:
            continue  # 空值头不发送（与 ref/client.js 一致）
        headers[k] = v
    headers["x-reading-request"] = f"{now_ms}-{int(time.time() * 997) % 2147483647}"
    for k, v in (extra_headers or {}).items():
        headers[k] = v

    if debug:
        print(f"[>] { 'POST' if body is not None else 'GET'} {url[:220]}")
        print(f"    签名头: " + ", ".join(sorted(k for k in headers if k.startswith("x-") or k.lower() in
                                              ("sdk-version", "passport-sdk-version"))))

    status, hdrs, raw = _http(url, "POST" if body is not None else "GET", headers, body)
    if debug:
        print(f"[<] HTTP {status}  Content-Type={hdrs.get('content-type','')}  len={len(raw)}")
    return status, raw


def _parse(raw):
    try:
        return json.loads(raw)
    except Exception:
        return None


def register_key(profile, user_id="0", key_version=0):
    """注册/获取正文内容密钥，返回 (key_hex, keyver)。"""
    plain = int(profile["device_id"]).to_bytes(8, "little") + int(user_id).to_bytes(8, "little")
    iv = uuid.uuid4().hex[:16].encode("ascii")
    ct = cbc_encrypt(plain, REGISTER_KEY, iv)
    content = base64.b64encode(iv + ct).decode("ascii")
    body = json.dumps({"content": content, "keyver": key_version},
                      separators=(",", ":")).encode("utf-8")

    print(f"\n[*] registerkey（keyver={key_version}）")
    status, raw = _send(REGISTER_PATH, device_pairs(profile), profile, body,
                        scheme_host=f"https://{READING_HOST}")
    j = _parse(raw)
    if j is None:
        raise RuntimeError(f"registerkey 非 JSON：status={status} body={raw[:300]!r}")
    if j.get("code") not in (0, "0", None):
        raise RuntimeError(f"registerkey 失败：code={j.get('code')} message={j.get('message') or j.get('msg')} "
                           f"body={raw[:400]!r}")
    data = j.get("data") or {}
    key = data.get("key")
    if not key:
        raise RuntimeError(f"registerkey 未返回 key：{raw[:400]!r}")

    raw_key = base64.b64decode(key)
    plain_key = cbc_decrypt(raw_key[16:], REGISTER_KEY, raw_key[:16], unpad=True)
    key_hex = plain_key.hex().upper()
    print(f"[+] key 已解出：{len(plain_key)} 字节，keyver={data.get('keyver')}，hex={key_hex}")
    return key_hex, data.get("keyver") or 0


class ApiError(RuntimeError):
    """带服务端 code 的接口错误，便于上层判断是否可降级。"""

    def __init__(self, code, message, detail=""):
        super().__init__(f"{message} (code={code}) {detail}".strip())
        self.code = code


def request_chapter(profile, book_id, item_id, mode="batch"):
    """请求正文。mode='batch' 用 batch_full，mode='full' 用单章 full。"""
    if mode == "full":
        path = READER_FULL_PATH
        pairs = device_pairs(profile) + [("book_id", str(book_id)), ("item_id", str(item_id))]
    else:
        path = BATCH_FULL_PATH
        pairs = device_pairs(profile) + [("book_id", str(book_id)), ("item_ids", str(item_id))]

    if not QUIET:
        print(f"\n[*] 请求正文 item_id={item_id}（{mode}）")
    status, raw = _send(path, pairs, profile, debug=not QUIET)
    j = _parse(raw)
    if j is None:
        raise ApiError("empty", f"{mode} 返回空包/非 JSON", f"status={status} body={raw[:300]!r}")
    if j.get("code") not in (0, "0", None):
        raise ApiError(j.get("code"), f"{mode} 失败：{j.get('message') or j.get('msg')}",
                       f"body={raw[:400]!r}")
    data = j.get("data")
    node = _find_content(data)
    if node is None:
        raise ApiError("empty", f"{mode} 响应里找不到 content 字段",
                       json.dumps(j, ensure_ascii=False)[:400])
    return node


def _find_content(obj):
    """在响应 JSON 里递归寻找带 content 的章节对象。"""
    if isinstance(obj, dict):
        if isinstance(obj.get("content"), str) and obj.get("content"):
            return obj
        for v in obj.values():
            got = _find_content(v)
            if got is not None:
                return got
    elif isinstance(obj, list):
        for v in obj:
            got = _find_content(v)
            if got is not None:
                return got
    return None


def decrypt_chapter(content_b64, key_hex, compress_status=0):
    raw = base64.b64decode(content_b64)
    if len(raw) <= 16:
        raise RuntimeError(f"密文过短：{len(raw)} 字节")
    iv, ct = raw[:16], raw[16:]
    key = bytes.fromhex(key_hex)
    if len(key) not in (16, 24, 32):
        key = (key_hex + "0" * 16).encode("utf-8")[:16]
    plain = cbc_decrypt(ct, key, iv, unpad=True)
    if compress_status == 1 or plain[:2] == b"\x1f\x8b":
        try:
            plain = gzip.decompress(plain)
        except Exception:
            pass  # 有些章节标了压缩但实际没压
    return plain.decode("utf-8", "replace")


_NAMED = {"amp": "&", "lt": "<", "gt": ">", "quot": '"', "apos": "'", "nbsp": " ",
          "ldquo": "“", "rdquo": "”", "lsquo": "‘", "rsquo": "’", "hellip": "…",
          "mdash": "—", "ndash": "–", "middot": "·"}


def _decode_entities(s):
    def repl(m):
        dec, hexv, name = m.group(1), m.group(2), m.group(3)
        if name:
            return _NAMED.get(name.lower(), m.group(0))
        try:
            code = int(dec) if dec else int(hexv, 16)
        except Exception:
            return m.group(0)
        if 0 < code <= 0x10FFFF:
            return chr(code)
        return m.group(0)
    return re.sub(r"&(?:#(\d{1,7})|#x([0-9a-fA-F]{1,6})|([a-zA-Z]{2,8}));", repl, s)


def markup_to_text(markup):
    """把 <p> 标记文本压平成纯文本段落。"""
    paras = []
    for m in re.finditer(r"<p\b[^>]*>([\s\S]*?)</p>", markup):
        text = _decode_entities(re.sub(r"<[^>]+>", "", m.group(1))).strip()
        if text:
            paras.append(text)
    if not paras:
        text = _decode_entities(re.sub(r"<[^>]+>", "", markup)).strip()
        if text:
            paras = [ln for ln in re.split(r"\n+", text) if ln.strip()]
    return paras


def _is_paid_flag(v):
    """
    判断目录里的付费标记是否为「真」。

    实测值可能是 0 / "0" / false / "False"，字符串 "0" 在 Python 里是 truthy，
    直接 if v 会误判（曾把 341 章全判成付费）。
    """
    if isinstance(v, bool):
        return v
    if isinstance(v, (int, float)):
        return v != 0
    if isinstance(v, str):
        return v.strip().lower() in ("1", "true", "yes")
    return False


def get_directory(book_id):
    """
    网页目录接口（免登录免签名）拿 allItemIds。

    返回 (all_ids, titles, locked)：
      locked —— 需要付费的章节 item_id 集合。

    只认 needPay：
      · isChapterLock  是「网页端阅读锁」，APP 接口照样能取正文
                       （实测 341 章为 True，但其中 162 章已成功下载），不能用
      · isPaidPublication 是整本书的属性，粒度不对

    提前过滤付费章，可以省掉每章 3~5 次注定失败的请求，
    这部分无效请求正是加速设备被限流的主因。
    """
    url = f"https://fanqienovel.com/api/reader/directory/detail?bookId={book_id}"
    req = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                      "(KHTML, like Gecko) Chrome/140.0.0.0 Safari/537.36",
        "Referer": f"https://fanqienovel.com/page/{book_id}",
    })
    with urllib.request.urlopen(req, timeout=25, context=CTX) as r:
        j = json.loads(r.read())
    data = j.get("data") or {}
    all_ids = data.get("allItemIds") or []
    titles = {}
    locked = set()
    for vol in data.get("chapterListWithVolume") or []:
        for ch in vol:
            cid = str(ch.get("itemId") or ch.get("item_id") or "")
            if cid:
                titles[cid] = ch.get("title") or ch.get("itemName") or ""
                if _is_paid_flag(ch.get("needPay")):
                    locked.add(cid)
    return all_ids, titles, locked


# ==========================================================================
#  PART 4  设备注册    （原 register.py）
# ==========================================================================
#     设备注册。三个必须对齐的点（缺一个就返回 device_id=0）：
#       1. 包体要用 tt_encrypt 加密成二进制，不能发明文 JSON
#       2. 信封格式固定：{"magic_tag":"ss_app_log","header":{…},"_gen_time":ms}
#       3. header 字段顺序必须严格照官方（见 REG_HEADER_ORDER）
#     注册这一步不需要任何签名头，但域名要带 -lq 后缀。

REG_AID = 1967
REG_PKG = "com.dragon.read"
REG_VERSION_NAME = "6.1.7.32"
REG_VERSION_CODE = 61732
REGISTER_HOST = "https://log5-applog-lq.fqnovel.com"
REG_REGISTER_PATH = "/service/2/device_register/"
REG_PROFILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "profile.json")
REG_CTX = ssl.create_default_context()

REG_DEVICE = {
    "brand": "Xiaomi", "model": "23127PN0CC", "osVersion": "14", "osApi": 34,
    "build": "UKQ1.230804.001", "channel": "xiaomi_1967_64",
}

REG_HEADER_ORDER = [
    "display_name", "update_version_code", "manifest_version_code", "app_version_minor",
    "aid", "channel", "package", "app_version", "version_code", "os", "os_version", "os_api",
    "device_model", "device_brand", "device_manufacturer", "cpu_abi", "language", "timezone",
    "access", "region", "tz_name", "tz_offset", "cdid", "openudid", "clientudid", "ipv6_list",
    "sim_serial_number", "oaid", "oaid_may_support", "req_id", "device_platform", "guest_mode",
    "is_system_app", "sdk_flavor", "device_id", "install_id",
]


def new_identity():
    return {
        "cdid": str(uuid.uuid4()),
        "openudid": uuid.uuid4().hex[:16],
        "clientudid": str(uuid.uuid4()),
        "oaid": str(uuid.uuid4()),
        "reqId": str(uuid.uuid4()),
    }


def reg_user_agent():
    d = REG_DEVICE
    return (f"{REG_PKG}/{REG_VERSION_CODE} (Linux; U; Android {d['osVersion']}; zh_CN; "
            f"{d['model']}; Build/{d['build']}; "
            f"Cronet/TTNetVersion:8d40f833 2026-03-03 QuicVersion:21ac1950 2025-11-18)")


def register_header(p, now_ms):
    oaid_obj = {
        "req_id": p["oaid"], "hw_id_version_code": "0", "take_ms": "6",
        "is_track_limited": "false", "query_times": "1",
        "id": p["oaid"], "time": str(now_ms - 200),
    }
    return {
        "display_name": "番茄免费小说",
        "update_version_code": REG_VERSION_CODE,
        "manifest_version_code": REG_VERSION_CODE,
        "app_version_minor": REG_VERSION_NAME,
        "aid": REG_AID,
        "channel": REG_DEVICE["channel"],
        "package": REG_PKG,
        "app_version": REG_VERSION_NAME,
        "version_code": REG_VERSION_CODE,
        "os": "Android",
        "os_version": REG_DEVICE["osVersion"],
        "os_api": REG_DEVICE["osApi"],
        "device_model": REG_DEVICE["model"],
        "device_brand": REG_DEVICE["brand"],
        "device_manufacturer": REG_DEVICE["brand"],
        "cpu_abi": "arm64-v8a",
        "language": "zh",
        "timezone": 8,
        "access": "wifi",
        "region": "CN",
        "tz_name": "Asia/Shanghai",
        "tz_offset": 28800,
        "cdid": p["cdid"],
        "openudid": p["openudid"],
        "clientudid": p["clientudid"],
        "ipv6_list": [],
        "sim_serial_number": [],
        "oaid": oaid_obj,
        "oaid_may_support": True,
        "req_id": p["reqId"],
        "device_platform": "android",
        "guest_mode": 0,
        "is_system_app": 0,
        "sdk_flavor": "china",
        "device_id": "0",
        "install_id": "0",
    }


def build_body(p, now_ms):
    header = register_header(p, now_ms)
    ordered = {k: header[k] for k in REG_HEADER_ORDER if k in header}
    for k in sorted(set(header) - set(ordered)):
        ordered[k] = header[k]
    plain = ('{"magic_tag":"ss_app_log","header":'
             + json.dumps(ordered, ensure_ascii=False, separators=(",", ":"))
             + ',"_gen_time":' + str(now_ms) + "}").encode("utf-8")
    gz = gzip.compress(plain, compresslevel=6, mtime=0)
    return tt_encrypt(gz)


def do_register(p, timeout=20):
    now_ms = int(time.time() * 1000)
    body = build_body(p, now_ms)
    url = f"{REGISTER_HOST}{REG_REGISTER_PATH}?req_id={p['reqId']}&tt_data=a"
    headers = {
        "User-Agent": reg_user_agent(),
        "Content-Type": "application/octet-stream;tt-data=a",
        "log-encode-type": "gzip",
        "sdk-version": "2",
        "passport-sdk-version": "5051452",
        "x-vc-bdturing-sdk-version": "4.0.3.cn",
        "x-ss-dp": str(REG_AID),
        "X-SS-STUB": hashlib.md5(body).hexdigest().upper(),
    }
    req = urllib.request.Request(url, data=body, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=REG_CTX) as r:
            return r.status, r.read()
    except urllib.error.HTTPError as e:
        return e.code, e.read()[:500]
    except Exception as e:
        return -1, f"{type(e).__name__}: {e}".encode()


# ==========================================================================
#  PART 5  设备池    （原 pool.py）
# ==========================================================================
#     设备池。核心目的：把「撞限流」变成「换一台继续」。
#       · 匿名设备十几次请求后开始返回 200 空包，单设备成功率约 50%
#       · 每台设备独立协商并缓存自己的密钥，不能跨设备复用
#       · 失败指数退避冷却，累计 4 次失败即弃用
#       · 可用设备不足时自动补注册

POOL_PATH = os.path.join(WORK_DIR, "devices.json")

# 冷却策略：第 n 次失败冷却 30 * 2^(n-1) 秒，上限 30 分钟
# （空包不代表设备被风控，30s 足够降温；60s 起步会让整个池子同步冷却）
BASE_COOLDOWN = 30
MAX_COOLDOWN = 1800
MAX_FAILS = 4          # 累计失败这么多次就标记 retired，不再使用

# ---- 每次启动都换全新设备（降低被风控关联、连带封禁的风险）----
FRESH_ON_EACH_RUN = True   # 关掉则复用池中已有设备
FRESH_COUNT = 8            # 每次启动注册多少台，也是「随时保持可用」的目标数量
MAX_SPAWN_TOTAL = 300      # 单次运行最多注册多少台（含启动与冷却补位，防止无限注册）


class Device:
    def __init__(self, data):
        self.data = data

    # --- 便捷访问 ---
    @property
    def device_id(self):
        return str(self.data["device_id"])

    @property
    def install_id(self):
        return str(self.data["install_id"])

    @property
    def fails(self):
        return int(self.data.get("fails", 0))

    @property
    def retired(self):
        return bool(self.data.get("retired"))

    def cooldown_left(self):
        return max(0, int(self.data.get("cooldown_until", 0)) - int(time.time()))

    def available(self):
        return not self.retired and self.cooldown_left() == 0

    def profile(self):
        """转成 py 需要的 profile 结构。"""
        return {
            "identity": self.data["identity"],
            "device_id": self.device_id,
            "install_id": self.install_id,
        }

    def label(self):
        return f"{self.device_id[-6:]}(f{self.fails})"


class DevicePool:
    def __init__(self, path=POOL_PATH):
        self.path = path
        self.devices = []
        self.spawned = 0        # 本次运行已注册的设备数（含启动时注册的）
        self._load()

    # ---------- 持久化 ----------
    def _load(self):
        if os.path.exists(self.path):
            try:
                with open(self.path, "r", encoding="utf-8") as f:
                    raw = json.load(f)
                self.devices = [Device(d) for d in raw.get("devices", [])]
            except Exception:
                self.devices = []
        if not self.devices:
            self._migrate_profile()

    def _migrate_profile(self):
        """把 register.py 之前存下的单个 profile.json 并入池，避免浪费。"""
        old = os.path.join(os.path.dirname(os.path.abspath(__file__)), "profile.json")
        if not os.path.exists(old):
            return
        try:
            with open(old, "r", encoding="utf-8") as f:
                p = json.load(f)
            if not p.get("device_id") or not p.get("install_id"):
                return
            self.devices.append(Device({
                "identity": p["identity"], "device_id": str(p["device_id"]),
                "install_id": str(p["install_id"]), "fails": 0,
                "cooldown_until": 0, "retired": False,
                "created_at": int(p.get("registered_at") or time.time()),
                "key_hex": None, "keyver": 0,
            }))
            self.save()
            print(f"  [i] 已从 profile.json 迁入设备 {self.devices[-1].label()}")
        except Exception:
            pass
    def save(self):
        tmp = self.path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"devices": [d.data for d in self.devices]}, f,
                      ensure_ascii=False, indent=2)
        os.replace(tmp, self.path)

    # ---------- 注册 ----------
    @staticmethod
    def _parse(raw):
        j = json.loads(raw)
        did = str(j.get("device_id_str") or j.get("device_id") or "0")
        iid = str(j.get("install_id_str") or j.get("install_id") or "0")
        if did == "0" or iid == "0":
            return None
        return did, iid

    def add_one(self, verbose=True, quick=False):
        """
        注册一个新设备并加入池。失败返回 None。

        quick=True：只试一次、不 sleep 重试。用于「冷却补位」——
        补位失败不该把下载卡住十几秒，跳过即可。
        """
        if self.spawned >= MAX_SPAWN_TOTAL:
            if verbose:
                print(f"  [!] 本次运行注册数已达上限 {MAX_SPAWN_TOTAL} 台，不再新增")
            return None
        self.spawned += 1
        max_try = 1 if quick else 3
        for attempt in range(1, max_try + 1):
            ident = new_identity()
            status, raw = do_register(ident)
            if status == 200:
                try:
                    got = self._parse(raw)
                except Exception:
                    got = None
                if got:
                    did, iid = got
                    d = Device({
                        "identity": ident, "device_id": did, "install_id": iid,
                        "fails": 0, "cooldown_until": 0, "retired": False,
                        "created_at": int(time.time()), "key_hex": None, "keyver": 0,
                    })
                    self.devices.append(d)
                    self.save()
                    if verbose:
                        print(f"  [+] 新设备 {d.label()} 已入库（池中共 {len(self.devices)} 台）")
                    return d
            if verbose:
                print(f"  [!] 设备注册第 {attempt} 次未签发（status={status}）")
            if attempt < max_try:
                time.sleep(4)
        return None

    def replenish(self, verbose=True):
        """
        冷却补位：只要有设备进入冷却，就补一台新的，保持「随时有设备可用」。
        老设备不会被删，冷却结束后自动重新参与调度。
        """
        while True:
            ready = [d for d in self.devices if d.available()]
            if len(ready) >= FRESH_COUNT:
                return
            d = self.add_one(verbose=False, quick=True)
            if d is None:
                return
            if verbose:
                print(f"  [+] 冷却补位 {d.label()}（可用 {len(ready) + 1} 台）")

    def ensure(self, minimum=1):
        """保证池里至少有 minimum 台可用设备（会补注册）。"""
        alive = [d for d in self.devices if not d.retired]
        guard = 0
        while len(alive) < minimum and guard < minimum * 2:
            guard += 1
            if self.add_one() is None:
                break
            alive = [d for d in self.devices if not d.retired]
        return alive

    def fresh_start(self, count=None):
        """
        每次启动换新设备。

        流程：
          1. 先注册 count 台全新设备（新 cdid/openudid/clientudid/oaid，互相无关联）
          2. 只有「新设备真的注册成功」才把旧设备标记 retired
             —— 万一新设备注册失败（IP 被限），旧设备还能兜底，程序不至于完全不可用

        返回新注册成功的设备列表（可能为空）。
        """
        count = FRESH_COUNT if count is None else count
        # 新设备注册成功后，旧设备（含已弃用的）全部清掉，devices.json 不会越跑越大
        old_ids = {d.device_id for d in self.devices}

        new_devs = []
        for i in range(1, count + 1):
            d = self.add_one(verbose=False)
            if d is not None:
                new_devs.append(d)
                print(f"  [+] 设备 {i}/{count}：{d.label()}")
            else:
                print(f"  [!] 设备 {i}/{count} 注册失败")

        if new_devs:
            # 新设备就位：把旧设备从池中彻底移除
            # （不只是标记 retired，避免 devices.json 越跑越大，也避免误复用）
            self.devices = [d for d in self.devices if d.device_id not in old_ids]
            self.save()
        return new_devs

    # ---------- 调度 ----------
    def acquire(self, exclude=()):
        """取一台可用设备（优先失败次数少的）。"""
        cands = [d for d in self.devices
                 if d.available() and d.device_id not in exclude]
        if not cands:
            return None
        cands.sort(key=lambda d: (d.fails, int(d.data.get("created_at", 0))))
        return cands[0]

    def mark_ok(self, dev):
        dev.data["fails"] = max(0, dev.fails - 1)
        dev.data["cooldown_until"] = 0
        dev.data["last_ok"] = int(time.time())
        self.save()

    def mark_fail(self, dev, reason="", hard=True):
        """
        hard=True：设备真的被风控（密钥协商失败等），累计 4 次弃用
        hard=False：瞬时空包/限流，只降温不弃用 —— 否则一个「空正文章节」
                    反复重试会把整个设备池烧光，后面的章节就全下不了了
        """
        if hard:
            dev.data["fails"] = dev.fails + 1
            if dev.fails >= MAX_FAILS:
                dev.data["retired"] = True
                print(f"  [x] 设备 {dev.label()} 累计失败 {dev.fails} 次，已弃用（{reason}）")
                self.save()
                self.replenish(verbose=True)
                return
        else:
            dev.data["fails"] = min(dev.fails + 1, MAX_FAILS - 1)
        cd = min(BASE_COOLDOWN * (2 ** (dev.fails - 1)), MAX_COOLDOWN)
        dev.data["cooldown_until"] = int(time.time()) + cd
        print(f"  [~] 设备 {dev.label()} 冷却 {cd}s（{reason}）")
        self.save()
        # 一进入冷却就补一台新设备顶上；老设备留在池里，冷却好了会重新被调度到
        self.replenish(verbose=True)

    def stats(self):
        alive = [d for d in self.devices if not d.retired]
        ready = [d for d in alive if d.available()]
        return f"池={len(self.devices)} 可用={len(ready)} 弃用={len(self.devices)-len(alive)}"

    # ---------- 每设备密钥 ----------
    def get_key(self, dev, force=False):
        """拿到（并缓存）该设备的内容密钥。失败抛异常。"""
        if not force and dev.data.get("key_hex"):
            return dev.data["key_hex"], int(dev.data.get("keyver") or 0)
        key_hex, keyver = register_key(dev.profile(), "0", 0)
        dev.data["key_hex"] = key_hex
        dev.data["keyver"] = keyver
        self.save()
        return key_hex, keyver


# ==========================================================================
#  PART 6  下载引擎    （原 download.py）
# ==========================================================================
#     下载引擎。
#       · fetch_one       一章失败就换设备重试，直到所有设备都试过
#       · jsonl 断点     每下完一章立刻 append，重跑按 item_id 跳过
#       · build_txt       不管下载顺序如何，最终 TXT 一律按目录顺序重建

STORE_DIR = os.path.join(WORK_DIR, "store")

# Windows 本地跑时成品放 D:\小说；Linux 容器里没有 D 盘，退回临时目录
# （云端接口本来就直接把正文返回给前端，不会真的落盘）
if os.name == "nt":
    OUTPUT_DIR = r"D:\小说"
else:
    OUTPUT_DIR = os.path.join(WORK_DIR, "output")


def log(msg=""):
    print(msg, flush=True)


def load_progress(book_id):
    """返回 {item_id: {"title":..., "text":...}}"""
    path = os.path.join(STORE_DIR, f"{book_id}.jsonl")
    done = {}
    if os.path.exists(path):
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                try:
                    rec = json.loads(line)
                    done[str(rec["item_id"])] = rec
                except Exception:
                    continue
    return done


def append_progress(book_id, item_id, title, text):
    os.makedirs(STORE_DIR, exist_ok=True)
    path = os.path.join(STORE_DIR, f"{book_id}.jsonl")
    with open(path, "a", encoding="utf-8") as f:
        f.write(json.dumps({"item_id": str(item_id), "title": title, "text": text},
                           ensure_ascii=False) + "\n")


def build_txt(book_id, ids, titles, done, out_path, skip_missing=False):
    """
    按目录顺序拼 TXT。

    skip_missing=True 时不写「（本章尚未下载）」占位，只输出已有正文，
    这样分多次、按不同范围下载也不会把之前下好的章节冲掉。
    """
    missing = 0
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(f"书籍ID：{book_id}\n")
        f.write(f"总章节：{len(ids)}  已下载：{len([i for i in ids if str(i) in done])}\n")
        f.write("=" * 46 + "\n")
        for idx, item in enumerate(ids, 1):
            rec = done.get(str(item))
            if not rec and skip_missing:
                missing += 1
                continue
            title = (rec or {}).get("title") or titles.get(str(item)) or f"第{idx}章"
            f.write(f"\n\n{title}\n\n")
            if rec and rec.get("text"):
                f.write(rec["text"])
            else:
                missing += 1
                f.write("（本章尚未下载）")
            f.write("\n")
    return missing


class FatalError(Exception):
    """确定性错误：换设备、重试都没用，必须立刻停下（书不存在、章节无权限等）。"""


class Pace:
    """
    自适应请求节奏（AIMD：加性增、乘性减）。

    固定 1 秒间隔有两个毛病：
      · 机械节奏本身就是很明显的机器人特征
      · 已经撞限流了还按原速硬顶，只会把设备烧得更快

    这里让间隔自己学习：连续成功就慢慢加速，一旦空包立刻翻倍拉长。
    """
    MIN_GAP = 0.6
    MAX_GAP = 8.0

    def __init__(self):
        self.gap = 1.0
        self.streak = 0

    def ok(self):
        self.streak += 1
        if self.streak >= 3:                      # 连续成功 3 章才加速，避免抖动
            self.gap = max(self.MIN_GAP, self.gap * 0.85)
            self.streak = 0

    def hit(self):
        self.streak = 0
        self.gap = min(self.MAX_GAP, self.gap * 2.0)   # 撞限流：间隔翻倍

    def sleep(self):
        time.sleep(self.gap)


MIN_CHAPTER_CHARS = 80            # 低于此字数视为「没真正拿到正文」，而不是正常短章
MAX_FETCH_ATTEMPTS = 40           # 单章最多尝试次数，防止无限循环
MAX_SPAWN_PER_CHAPTER = 3         # 单章内最多补注册几台新设备（防止疯狂注册）
SHORT_DEVICE_LIMIT = 3            # 换几台设备都拿到「异常正文」就判定该章无正文，直接跳过
EARLY_WAIT_LIMIT = 15             # 最近一台设备还要等这么久，就不干等，直接放弃本章
MAX_WAIT_CYCLES = 2               # 连续干等这么多轮仍无可用设备 → 本章放弃，交给下一轮
NO_PERMISSION_CODES = {"101009"}  # 服务端明确无权限（付费章节）


def fetch_one(pool, book_id, item_id, pace=None):
    """
    用设备池取一章。成功返回 (title, text, dev)。

    失败分三类处理，不再一律「换设备」：
      · 瞬时限流（空包 / 200 无内容）             → 降温、换设备、放慢节奏，
                                                   不把设备烧成「弃用」
      · 正文异常（拿到了内容但解密结果不像正文）    → 换几台设备仍异常就跳过该章
      · 确定性错误（无权限 / 书不存在）             → 抛 FatalError，上层直接跳过
    """
    tried = set()
    short_devs = set()
    last_err = None
    attempts = 0
    spawned = 0
    idle_cycles = 0

    while attempts < MAX_FETCH_ATTEMPTS:
        attempts += 1
        dev = pool.acquire(exclude=tried)
        if dev is None:
            # 没有可用设备时，优先「补注册一台」而不是干等冷却：
            # 旧设备往往已经被风控标记，等 60~120s 基本也还是失败，
            # 反而比重新注册一台（约 1 秒）慢得多。
            if spawned < MAX_SPAWN_PER_CHAPTER:
                spawned += 1
                fresh = pool.add_one(verbose=False)
                if fresh is not None:
                    log(f"  [+] 补注册 {fresh.label()}（原有设备均在冷却）")
                    dev = fresh
            if dev is None:
                alive = [d for d in pool.devices if not d.retired]
                if not alive:
                    raise ApiError("no_device", "设备池为空且补注册失败", str(last_err))
                wait = min(d.cooldown_left() for d in alive)
                # 离解冻还早（>15s）就不傻等了：等完大概率还是空包，
                # 只会像以前那样卡在「等待 58s」反复循环。直接放弃本章，交给下一轮。
                if wait > EARLY_WAIT_LIMIT:
                    raise ApiError("cooled", f"全部设备冷却（最近一台还要 {wait}s）", "")
                idle_cycles += 1
                if idle_cycles > MAX_WAIT_CYCLES:
                    raise ApiError("cooled", f"连续等待 {idle_cycles} 轮仍无可用设备", "")
                log(f"  [..] 全部设备冷却中，等待 {max(wait, 1)}s")
                time.sleep(max(wait, 1))
                tried.clear()
                continue
        idle_cycles = 0

        tried.add(dev.device_id)
        try:
            key_hex, _ = pool.get_key(dev)
            node = request_chapter(dev.profile(), book_id, item_id, "full")

            if str(node.get("crypt_status")) == "2":
                key_hex, keyver = register_key(
                    dev.profile(), "0", int(node.get("key_version") or 0))
                dev.data["key_hex"] = key_hex
                dev.data["keyver"] = keyver
                pool.save()
                node = request_chapter(dev.profile(), book_id, item_id, "full")

            try:
                markup = decrypt_chapter(node["content"], key_hex,
                                         int(node.get("compress_status") or 0))
            except Exception as de:
                # 解不出内容：可能是这台设备的密钥不对，换设备再试，不算设备故障
                raise ApiError("short", f"解密失败 {type(de).__name__}", "") from de
            text = "\n".join(markup_to_text(markup))

            # 完整性校验：正常正文必然是一段 HTML（注意番茄的正文以
            # 「<!--?xml ...?>」注释开头，不是「<?xml」）。只要解密出来是合法
            # HTML，就算文字很短（有的章节正文就是空/只有一行）也算成功；
            # 反之解密结果不像 HTML，说明密钥/内容不对，换设备重试。
            head = markup.lstrip()[:400]
            looks_html = head.startswith("<") and (
                "DOCTYPE" in head or "<?xml" in head or "<p" in head)
            if len(text.strip()) < MIN_CHAPTER_CHARS and not looks_html:
                raise ApiError("short", f"正文格式异常({len(text.strip())}字)", "")

            if pace:
                pace.ok()
            return node.get("title") or "", text, dev

        except ApiError as e:
            last_err = e
            code = str(getattr(e, "code", ""))
            msg = str(e)

            if code in NO_PERMISSION_CODES:
                # 付费/无权限章节：再多设备也拿不到，立刻终止这一章
                raise FatalError(f"无权限（{msg[:40]}），多为付费章节") from e

            if code == "short":
                # 内容拿到了但不像正常正文：换几台设备都不行就判定该章本身没有正文，
                # 直接跳过。绝不弃用设备，否则后面的章节会被连累。
                short_devs.add(dev.device_id)
                if len(short_devs) >= SHORT_DEVICE_LIMIT:
                    raise FatalError(f"这章服务端没有正文（{msg[:30]}）") from e
                log(f"  [..] 正文异常，换设备重试（{len(short_devs)}/{SHORT_DEVICE_LIMIT}）")
                continue

            if code in ("empty", "no_device") or "空包" in msg:
                if pace:
                    pace.hit()
                # 瞬时限流：只降温，不累计到「弃用」，避免一个坏章节烧光设备池
                pool.mark_fail(dev, "空包/限流", hard=False)
                continue

            pool.mark_fail(dev, f"code={code} {msg[:40]}")
            continue

        except RuntimeError as e:
            # register_key 失败走这里：设备已被风控标记，密钥协商不通过
            last_err = e
            dev.data["key_hex"] = None
            if pace:
                pace.hit()
            pool.mark_fail(dev, f"密钥协商失败 {str(e)[:40]}")
            continue

        except Exception as e:
            last_err = e
            pool.mark_fail(dev, f"{type(e).__name__}")
            continue

    raise ApiError("exhausted", f"尝试 {MAX_FETCH_ATTEMPTS} 次仍未成功", str(last_err))


# ==========================================================================
#  PART 7  交互界面    （原 main.py）
# ==========================================================================
#     交互界面。仅依赖 input()/print()，无需任何 UI 库。
#       · 搜索走带签名的 APP 接口（网页搜索接口已下线）
#       · 支持书名搜索 / 直接粘贴书籍 ID 或链接
#       · 可选全本、指定章节、只下前 N 章

#!/usr/bin/env python3


QUIET = True   # 关掉底层请求日志，界面更干净

LINE = "=" * 52


# ---------------- 输入辅助 ----------------

def ask(prompt, default=""):
    """读一行输入，EOF/中断时返回 None。"""
    try:
        s = input(prompt).strip()
    except (EOFError, KeyboardInterrupt):
        print()
        return None
    return s if s else default


def ask_int(prompt, lo, hi, default=None):
    while True:
        s = ask(prompt, "" if default is None else str(default))
        if s is None:
            return None
        if s == "" and default is not None:
            return default
        try:
            v = int(s)
            if lo <= v <= hi:
                return v
        except ValueError:
            pass
        print(f"    请输入 {lo} ~ {hi} 之间的数字")


# ---------------- 搜索 ----------------

def search_books(keyword, limit=10):
    """
    走签名后的 APP 搜索接口，返回书籍列表。

    注意：该接口硬性只返回 10 条，且 offset / count 都被服务端忽略
    （实测 offset=0/10/20、count=20/30 结果完全相同），所以无法翻页。
    想找得更准只能靠更精确的关键词。
    """
    prof = load_profile()
    pairs = device_pairs(prof) + [
        ("query", keyword), ("offset", "0"), ("count", str(limit))]
    status, raw = _send("/reading/bookapi/search/page/v/", pairs, prof, debug=False)
    if not raw:
        raise ApiError("empty", "搜索返回空包（可能被限流，稍后再试）", f"status={status}")

    import json
    j = json.loads(raw)
    if j.get("code") not in (0, "0", None):
        raise ApiError(j.get("code"), f"搜索失败：{j.get('message')}", "")

    out = []
    for cell in j.get("data") or []:
        for b in (cell.get("book_data") or []):
            if not b.get("book_name"):
                continue
            out.append({
                "book_id": str(b.get("book_id")),
                "name": b.get("book_name"),
                "author": b.get("author") or "未知",
                "status": "连载中" if str(b.get("creation_status")) == "0" else "已完结",
                "serial_count": b.get("serial_count") or "?",
                "read_count": b.get("read_count") or 0,
                "abstract": (b.get("abstract") or "").replace("\n", " ")[:52],
            })
    return out


def show_results(books):
    print()
    for i, b in enumerate(books, 1):
        rd = b["read_count"]
        rd_s = f"{rd/10000:.1f}万" if isinstance(rd, int) and rd >= 10000 else str(rd)
        print(f"  [{i:2d}] {b['name']}")
        print(f"       作者：{b['author']}   {b['status']}   共 {b['serial_count']} 章   {rd_s} 人在读")
        if b["abstract"]:
            print(f"       简介：{b['abstract']}…")
        print()


def book_name_from_id(book_id):
    """没书名时用网页 <title> 兜底。"""
    try:
        import ssl
        import urllib.request
        req = urllib.request.Request(
            f"https://fanqienovel.com/page/{book_id}",
            headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                                   "AppleWebKit/537.36 (KHTML, like Gecko) "
                                   "Chrome/140.0.0.0 Safari/537.36"})
        with urllib.request.urlopen(req, timeout=15,
                                    context=ssl.create_default_context()) as r:
            html = r.read().decode("utf-8", "replace")
        m = re.search(r"<title>(.*?)</title>", html, re.S)
        if m:
            t = re.split(r"[-_|]", m.group(1))[0].strip()
            # 去掉「完整版在线免费阅读」这类站点后缀
            t = re.split(r"(完整版|全文|免费阅读|在线阅读|最新章节|无弹窗|番茄小说)", t)[0].strip()
            if t:
                return t
    except Exception:
        pass
    return f"书籍{book_id}"


def resolve_share_link(url):
    """
    解析 App 分享短链（changdunovel.com/t/xxx、fqnovel.com/...）。

    短链本身不含数字，必须 HTTP 跟随 302 到 book-share 页，再从
    跳转后的 URL 里取 book_id 参数。
    """
    req = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (Linux; Android 14; 23127PN0CC) "
                      "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/140.0.0.0 "
                      "Mobile Safari/537.36",
    })
    with urllib.request.urlopen(req, timeout=15, context=CTX) as r:
        final = r.geturl()
    m = re.search(r"[?&]book_id=(\d{15,25})", final)
    return m.group(1) if m else None


def extract_book_id(s):
    """支持纯 ID、https://fanqienovel.com/page/123 以及 App 分享短链。"""
    if s.isdigit():
        return s
    m = re.search(r"(\d{15,25})", s)
    if m:
        return m.group(1)
    if s.startswith("http"):
        try:
            return resolve_share_link(s)
        except Exception:
            return None
    return None


# ---------------- 下载 ----------------

def do_download(book_id, book_name, start, end, pool, dir_data=None):
    """
    dir_data 允许上层把已经取到的 (ids, titles, locked) 传进来，
    避免「选章数」和「开始下载」各取一次目录（目录接口也可能被限流）。
    """
    if dir_data:
        ids, titles, locked = dir_data
    else:
        ids, titles, locked = get_directory(book_id)
    total = len(ids)
    if total == 0:
        print("  ✗ 拿不到目录（书可能已下架）")
        return
    end = min(end, total)

    # all_ids 用于拼 TXT（保证多次、分范围下载时旧章节不丢），
    # out_ids 是本次选择的范围，只用于统计与付费章过滤
    all_ids = [str(x) for x in ids]
    out_ids = [str(x) for x in ids[start - 1:end]]
    # 实际下载的目标：剔除付费/锁定章节
    locked_in_range = [t for t in out_ids if t in locked]
    targets = [t for t in out_ids if t not in locked]

    done = load_progress(book_id)
    already = len([t for t in targets if t in done])
    print(f"\n  书名：{book_name}")
    print(f"  章节：共 {total} 章，本次范围 第 {start}~{end} 章")
    if locked_in_range:
        print(f"  付费/锁定：{len(locked_in_range)} 章，自动跳过（匿名设备无法获取）")
    if already:
        print(f"  已有进度：范围内已下 {already} 章，将自动续传")
    print(f"  设备池：{pool.stats()}")

    safe = re.sub(r"[\\/:*?\"<>|]", "_", book_name)[:40]
    os.makedirs(OUTPUT_DIR, exist_ok=True)
    out_path = os.path.join(OUTPUT_DIR, f"{safe}_{book_id}.txt")

    if not targets:
        print("\n  ⚠ 范围内全是付费/锁定章节，匿名设备无法下载")
        return

    missing = [t for t in targets if t not in done]
    if not missing:
        print("\n  ✓ 范围内已全部下载完成")
        build_txt(book_id, all_ids, titles, done, out_path, skip_missing=True)
        print(f"  输出：{out_path}")
        return

    print(f"  开始下载，剩余 {len(missing)} 章…\n")
    t0 = time.time()
    ok = fail = 0
    pace = Pace()          # 自适应节奏：成功加速、被限流拉长
    used = {}              # 统计每台设备贡献了多少章
    last_written = len(targets) - len(missing)

    for rnd in range(1, 31):
        if not missing:
            break
        if rnd > 1:
            # 等「最早解冻」的那台设备，而不是固定 10s 白跑一轮
            waits = [d.cooldown_left() for d in pool.devices
                     if not d.retired and d.cooldown_left() > 0]
            gap = min(waits) if waits else 10
            gap = min(max(gap, 5), 90)
            print(f"\n  ── 第 {rnd} 轮，还剩 {len(missing)} 章（{gap}s 后重试）──\n")
            time.sleep(gap)

        for item in list(missing):
            hint = titles.get(item, "")
            try:
                title, text, dev = fetch_one(pool, book_id, item, pace=pace)
                pool.mark_ok(dev)
                done[item] = {"item_id": item, "title": title or hint, "text": text}
                append_progress(book_id, item, title or hint, text)
                missing.remove(item)
                ok += 1
                used[dev.device_id] = used.get(dev.device_id, 0) + 1
                got = len(targets) - len(missing)
                seg = int(got / len(targets) * 18)
                bar = "█" * seg + "░" * (18 - seg)
                print(f"  [{bar}] {got}/{len(targets)}  "
                      f"{(title or hint)[:26]}  ({len(text)}字)  间隔{pace.gap:.1f}s")
            except FatalError as e:
                # 确定性错误（付费/无权限/书没了）：这章永远拿不到，直接移出待办
                print(f"  [跳过] {hint[:20]} — {e}")
                missing.remove(item)
                fail += 1
                continue
            except Exception as e:
                # 设备全在冷却：本轮不再逐章空转打印失败，等下一轮统一解冻重试
                if str(getattr(e, "code", "")) == "cooled":
                    print("  [..] 设备全部冷却，提前结束本轮，稍后自动重试")
                    break
                fail += 1
                print(f"  [···] 失败：{hint[:20]} -> {type(e).__name__}: {str(e)[:50]}")
                time.sleep(2)
                continue
            pace.sleep()      # 节奏统一由 Pace 控制，不再用固定 sleep

        # 每轮结束落一次盘；只有真有新增才重写，避免整本反复重写
        cur = len(targets) - len(missing)
        if cur > last_written:
            build_txt(book_id, all_ids, titles, done, out_path, skip_missing=True)
            last_written = cur

    build_txt(book_id, all_ids, titles, done, out_path, skip_missing=True)
    real_miss = len(missing)
    cost = time.time() - t0
    done_cnt = len(targets) - len(missing)

    print(f"\n  ────────────────────────────────")
    print(f"  完成 {done_cnt}/{len(targets)} 章，耗时 {cost/60:.1f} 分钟")
    if done_cnt:
        print(f"  平均 {cost/done_cnt:.1f} 秒/章    末次间隔 {pace.gap:.1f}s")
    if used:
        top = sorted(used.items(), key=lambda kv: -kv[1])[:3]
        print("  设备贡献：" + "、".join(f"{k[-6:]}×{v}" for k, v in top))
    print(f"  输出：{out_path}")

    if real_miss:
        print(f"  还有 {real_miss} 章没下完（被限流）。重跑会自动续传。")
        if ok == 0:
            print("  ⚠ 本轮 0 成功：可能签名已过期或整体被限流，建议稍后再试")
    else:
        print("  ✓ 全部完成")

# ---------------- 主流程：输入 → 选书 → 选章数 → 下载 ----------------

def menu_view():
    """列出已下载的书和缓存进度（输出目录 + 程序目录都看）。"""
    print()
    files = []
    for d in (OUTPUT_DIR, HERE):
        if os.path.isdir(d):
            for f in os.listdir(d):
                if f.endswith(".txt") and f not in files:
                    files.append(f)
    files.sort()
    if not files:
        print("  还没有下载任何书")
        return
    for i, f in enumerate(files, 1):
        p = os.path.join(OUTPUT_DIR, f)
        if not os.path.exists(p):
            p = os.path.join(HERE, f)
        kb = os.path.getsize(p) / 1024
        m = re.search(r"_(\d{15,25})\.txt$", f)
        bid = m.group(1) if m else ""
        cnt = 0
        if bid:
            store = os.path.join(STORE_DIR, f"{bid}.jsonl")
            if os.path.exists(store):
                with open(store, "r", encoding="utf-8") as fh:
                    cnt = sum(1 for line in fh if line.strip())
        print(f"  [{i}] {f}  ({kb:.0f} KB)  已缓存 {cnt} 章")
    print()


def choose_range(total):
    """
    让用户决定下多少章。

        回车 / a / all / 全部   全本
        50                     前 50 章
        100-200                第 100 到第 200 章
    """
    print(f"\n  共 {total} 章，要下载多少？")
    print("    回车 / a → 全本")
    print("    数字     → 前 N 章（例：50）")
    print("    a-b      → 第 a 到 b 章（例：100-200）")
    while True:
        s = ask("  请输入：")
        if s is None:                      # Ctrl+C / EOF
            return None
        s = s.strip()
        if s == "":
            return 1, total
        # 输入 a / all / q / 全部 / 全本 等任意「全」字符，直接下整本
        if s.lower() in ("a", "all", "q", "full", "全部", "全本", "整本", "*"):
            return 1, total
        m = re.fullmatch(r"(\d+)\s*[-~]\s*(\d+)", s)
        if m:
            a, b = int(m.group(1)), int(m.group(2))
            a, b = max(1, min(a, total)), max(1, min(b, total))
            if a > b:
                a, b = b, a
            return a, b
        if s.isdigit():
            n = int(s)
            if n <= 0:
                print("  ✗ 章数要大于 0")
                continue
            return 1, min(n, total)
        print("  ✗ 看不懂，请输入数字、a-b、a（全本），或直接回车下全本")


def pick_from_search(keyword):
    """按书名搜索并让用户选一本。返回 (book_id, name) 或 None。"""
    print(f"\n  正在搜索「{keyword}」…")
    books = search_books(keyword)
    if not books:
        print("  ✗ 没搜到结果，换个关键词试试")
        return None
    show_results(books)
    if len(books) >= 10:
        print("  提示：接口只返回前 10 条，可用更精确的书名缩小范围\n")
    c = ask_int(f"  选择要下载的书（1-{len(books)}，0 取消）：", 0, len(books))
    if not c:
        return None
    b = books[c - 1]
    return b["book_id"], b["name"]


def download_book(pool, book_id, book_name=None):
    """取目录 → 选章数 → 下载 → 落 TXT。"""
    try:
        dir_data = get_directory(book_id)
    except Exception as e:
        print(f"  ✗ 取目录失败：{e}")
        return
    ids, titles, locked = dir_data
    total = len(ids)
    if not total:
        print("  ✗ 目录为空（书可能已下架）")
        return

    if not book_name:
        book_name = book_name_from_id(book_id)
    print(f"\n  《{book_name}》 共 {total} 章")
    if locked:
        print(f"  其中 {len(locked)} 章为付费/锁定，将自动跳过")

    rng = choose_range(total)
    if not rng:
        return
    do_download(book_id, book_name, rng[0], rng[1], pool, dir_data=dir_data)

    # 同一本书可能因为「搜索到的书名」和「网页标题」不同而留下多份 TXT，
    # 这里只保留本次生成的这一份（新文件确实存在时才清理旧文件）
    safe = re.sub(r'[\\/:*?"<>|]', "_", book_name)[:40]
    keep = f"{safe}_{book_id}.txt"
    if os.path.isdir(OUTPUT_DIR) and os.path.exists(os.path.join(OUTPUT_DIR, keep)):
        for f in os.listdir(OUTPUT_DIR):
            if f.endswith(f"_{book_id}.txt") and f != keep:
                try:
                    os.remove(os.path.join(OUTPUT_DIR, f))
                    print(f"  已清理旧文件：{f}")
                except OSError:
                    pass


def run_once(pool):
    """
    一次完整使用：输入 → 搜索/定位 → 选书 → 选章数 → 下载。
    返回 False 表示用户要退出。
    """
    s = ask("\n  输入书名 / 书籍链接 / ID（l 查看已下载，回车退出）：")
    if s is None or s == "":
        return False
    if s.lower() in ("l", "ls", "list"):
        menu_view()
        return True

    # ① 链接或纯 ID：直接定位，跳过搜索（含 App 分享短链，extract_book_id 会跟随跳转）
    bid = extract_book_id(s)
    if bid and (s.isdigit() or s.startswith("http")):
        download_book(pool, bid, None)
        return True

    # ② 书名：搜索后让用户挑
    try:
        picked = pick_from_search(s)
    except Exception as e:
        print(f"  ✗ 搜索失败：{e}")
        return True
    if not picked:
        return True
    download_book(pool, picked[0], picked[1])
    return True


def ensure_pool(pool):
    """池里可用设备不足时补注册。"""
    alive = [d for d in pool.devices if not d.retired]
    if len(alive) < 2:
        print("  首次使用，正在注册设备（约 10 秒）…")
        pool.ensure(minimum=3)
        print(f"  ✓ {pool.stats()}")


def acquire_instance_lock():
    """
    单实例锁。两个进程同时跑会互相覆盖 devices.json、并发追加同一个 jsonl。
    用系统级文件锁，进程退出（含崩溃）自动释放。
    """
    path = os.path.join(HERE, "run.lock")
    f = open(path, "a+")
    try:
        if os.name == "nt":
            import msvcrt
            # Windows 不允许锁定超出文件末尾的区域，空文件会直接 Permission denied，
            # 所以先确保文件至少有 1 个字节
            f.seek(0, os.SEEK_END)
            if f.tell() == 0:
                f.write("0")
                f.flush()
            f.seek(0)
            msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(f.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        return f
    except OSError:
        f.close()
        return None


def main():
    try:
        sys.stdout.reconfigure(encoding="utf-8")   # 中文免 chcp
    except Exception:
        pass

    lock = acquire_instance_lock()
    if lock is None:
        print("\n  ⚠ 已经有一个实例在运行。")
        print("    请先关掉另一个窗口，或删除 pyfanqie\\run.lock 后重试。\n")
        return 1

    print()
    print("╔" + "═" * 50 + "╗")
    print("║" + "  番茄小说下载器 · 纯 Python".ljust(44) + "║")
    print("╚" + "═" * 50 + "╝")

    pool = DevicePool()
    if FRESH_ON_EACH_RUN:
        print(f"  正在注册 {FRESH_COUNT} 台本次专用设备（每台约 1 秒）…")
        new_devs = pool.fresh_start()
        if new_devs:
            print(f"  ✓ 本次新设备 {len(new_devs)} 台："
                  + "、".join(d.label() for d in new_devs))
            print(f"    {pool.stats()}")
        else:
            print("  ⚠ 新设备注册失败（网络受限或已限流），暂用池中已有设备")
            ensure_pool(pool)
    else:
        ensure_pool(pool)

    # 主循环：每轮处理一本书，下完回到输入，可继续下另一本
    while True:
        try:
            if run_once(pool) is False:
                break
        except KeyboardInterrupt:
            print("\n  已中断（进度已保存，下次继续输入即可续传）")
        except Exception as e:
            print(f"\n  ✗ 出错了：{type(e).__name__}: {e}")

    print("\n  再见。\n")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except KeyboardInterrupt:
        print("\n  已退出\n")

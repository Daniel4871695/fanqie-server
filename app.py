# -*- coding: utf-8 -*-
"""
番茄下载器 · 云端服务端（供 Hugging Face Spaces / 任意 Docker 平台）

只提供接口，不做页面。所有输出直接以文本形式返回，不落盘、不保留文件。

接口：
  GET /api/health
      返回 {"ok": true, "devices": "..."} 
  GET /api/search?q=关键词
      返回 JSON：搜到的书列表（最多 10 条）
  GET /api/directory?book_id=123
      返回 JSON：总章数、付费章数、书名
  GET /api/download?book_id=123&start=1&end=50
      返回 text/plain（UTF-8），即 TXT 内容；
      不带 end 表示下到最后一章，不带 start 表示从第 1 章开始。
      建议分批调用（比如每次 20 章），避免单次请求太久被平台代理超时。

启动：python app.py   （默认端口 7860，可用环境变量 PORT 覆盖）
"""

import json
import os
import sys
import tempfile
import threading
import urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

# 确保导入的是本目录下的 fanqie_all.py（避免环境里同名模块抢先命中）
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fanqie_all as F

F.QUIET = True

PORT = int(os.environ.get("PORT", "7860"))
POOL = F.DevicePool()
POOL_LOCK = threading.Lock()      # 设备池初始化一次
JOB_LOCK = threading.Lock()       # 同一时间只跑一个下载任务


def ensure_pool():
    """第一次请求时注册设备；之后复用（HF 免费实例重启会清空，正常现象）。"""
    global POOL
    with POOL_LOCK:
        alive = [d for d in POOL.devices if not d.retired and d.available()]
        if alive:
            return
        if F.FRESH_ON_EACH_RUN:
            new_devs = POOL.fresh_start()
            print(f"[pool] fresh_start -> {len(new_devs)} 台", flush=True)
        if not [d for d in POOL.devices if not d.retired]:
            POOL.ensure(minimum=min(3, F.FRESH_COUNT))
        print(f"[pool] {POOL.stats()}", flush=True)


def do_search(keyword):
    ensure_pool()
    return F.search_books(keyword)


def do_directory(book_id):
    ensure_pool()
    ids, titles, locked = F.get_directory(book_id)
    return ids, titles, locked


def do_download(book_id, start, end):
    """下载指定范围，返回 (文件名, TXT 正文)。"""
    ensure_pool()
    ids, titles, locked = do_directory(book_id)
    total = len(ids)
    if total == 0:
        raise RuntimeError("目录为空（书可能已下架）")
    start = max(1, int(start or 1))
    end = total if not end else min(int(end), total)
    if start > end:
        start, end = end, start

    done = F.load_progress(book_id)
    for item in [str(x) for x in ids[start - 1:end]]:
        if item in locked or item in done:
            continue
        try:
            title, text, _dev = F.fetch_one(POOL, book_id, item)
        except F.FatalError as e:
            print(f"[skip] {item}: {e}", flush=True)
            continue
        except Exception as e:
            print(f"[fail] {item}: {type(e).__name__} {e}", flush=True)
            continue
        done[item] = {"item_id": item, "title": title, "text": text}

    all_ids = [str(x) for x in ids]
    name = F.book_name_from_id(book_id)
    out_path = os.path.join(tempfile.gettempdir(), f"{book_id}.txt")
    F.build_txt(book_id, all_ids, titles, done, out_path, skip_missing=True)
    with open(out_path, "r", encoding="utf-8") as fh:
        body = fh.read()
    try:
        os.remove(out_path)
    except OSError:
        pass
    return name, body


class Handler(BaseHTTPRequestHandler):
    server_version = "FanqieServer/1.0"

    # ---------- 工具 ----------
    def _cors(self):
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "*")

    def _send(self, code, body, ctype="application/json; charset=utf-8", extra=None):
        raw = body.encode("utf-8") if isinstance(body, str) else body
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(raw)))
        self._cors()
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(raw)

    def _json(self, code, obj):
        self._send(code, json.dumps(obj, ensure_ascii=False))

    def log_message(self, fmt, *args):
        print("[http] " + fmt % args, flush=True)

    # ---------- 路由 ----------
    def do_OPTIONS(self):
        self.send_response(204)
        self._cors()
        self.end_headers()

    def do_GET(self):
        u = urllib.parse.urlparse(self.path)
        q = urllib.parse.parse_qs(u.query)

        try:
            if u.path in ("/", "/api/health"):
                self._json(200, {"ok": True, "devices": POOL.stats(),
                                 "endpoints": ["/api/search?q=", "/api/directory?book_id=",
                                               "/api/download?book_id=&start=&end="]})

            elif u.path == "/api/search":
                kw = (q.get("q") or [""])[0].strip()
                if not kw:
                    return self._json(400, {"error": "缺少参数 q"})
                books = do_search(kw)
                return self._json(200, {"keyword": kw, "count": len(books), "books": books})

            elif u.path == "/api/directory":
                book_id = (q.get("book_id") or [""])[0].strip()
                if not book_id:
                    return self._json(400, {"error": "缺少参数 book_id"})
                ids, titles, locked = do_directory(book_id)
                return self._json(200, {
                    "book_id": book_id,
                    "name": F.book_name_from_id(book_id),
                    "total": len(ids),
                    "paid": len(locked),
                    "chapters": [{"index": i + 1, "item_id": str(x),
                                  "title": titles.get(str(x), ""),
                                  "paid": str(x) in locked}
                                 for i, x in enumerate(ids)],
                })

            elif u.path == "/api/download":
                book_id = (q.get("book_id") or [""])[0].strip()
                if not book_id:
                    return self._json(400, {"error": "缺少参数 book_id"})
                if not JOB_LOCK.acquire(blocking=False):
                    return self._json(429, {"error": "已有下载任务在跑，请稍后再试"})
                try:
                    name, body = do_download(book_id, q.get("start", ["1"])[0],
                                             q.get("end", [""])[0])
                finally:
                    JOB_LOCK.release()
                fname = urllib.parse.quote(f"{name}_{book_id}.txt")
                return self._send(200, body, "text/plain; charset=utf-8", {
                    "Content-Disposition": f"attachment; filename*=UTF-8''{fname}",
                })

            else:
                self._json(404, {"error": "接口不存在"})

        except Exception as e:
            self._json(500, {"error": f"{type(e).__name__}: {e}"})


def main():
    print(f"[boot] 端口 {PORT}，开始监听…", flush=True)
    ThreadingHTTPServer(("0.0.0.0", PORT), Handler).serve_forever()


if __name__ == "__main__":
    main()

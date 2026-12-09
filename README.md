---
title: Fanqie Novel Server
emoji: 📚
colorFrom: gray
colorTo: blue
sdk: docker
app_port: 7860
pinned: false
---

# 番茄下载器 · 服务端

纯 Python 标准库实现，无需第三方依赖。提供 JSON/文本接口，不保存任何文件。

## 接口

- `GET /api/health`
- `GET /api/search?q=关键词`
- `GET /api/directory?book_id=123`
- `GET /api/download?book_id=123&start=1&end=20`

`/api/download` 直接返回 TXT 文本（UTF-8）。建议分批请求（每次 10~20 章），
避免单次请求太久被平台代理超时。

## 说明

- 设备池在首次请求时注册；免费实例重启后设备会重新注册
- 同一时间只处理一个下载任务，其它请求返回 429

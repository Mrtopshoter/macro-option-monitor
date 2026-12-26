#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
美股期权微观结构与流动性踩踏监控看板 - 本地实时数据服务 (server.py)
启动方式：
  python3 server.py [--host 127.0.0.1] [--port 8765]
功能：
  1. 仅白名单静态托管 index.html 与 data/latest_market_data.json (/api/latest)，阻断 .git/、*.py、tests/、scripts/
  2. 提供 POST /api/refresh 接口：线程安全 Single-Flight 合并并发刷新请求、原子落盘、Origin/Host 校验
  3. 仅在绑定本地回环地址 (127.0.0.1 / localhost / ::1) 时附带 CORS 响应头与 OPTIONS 预检支持
"""

from __future__ import annotations

import argparse
import http.server
import json
import socketserver
import threading
import traceback
import urllib.parse
from pathlib import Path
from typing import Any, Dict, Optional, Tuple

import update_data

BASE_DIR = Path(__file__).resolve().parent
LOOPBACK_HOSTS = frozenset({"127.0.0.1", "localhost", "::1"})


class RefreshSingleFlight:
    """Thread-safe single-flight coalescer for POST /api/refresh."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._in_flight: Optional[Dict[str, Any]] = None

    def execute(self, fn) -> Tuple[Optional[Dict[str, Any]], Optional[str], bool]:
        """Run `fn` if idle, or wait for the in-flight run to complete and share its outcome.
        Returns (dataset, error_msg, coalesced).
        """
        with self._lock:
            if self._in_flight is not None:
                flight = self._in_flight
                leader = False
            else:
                flight = {"event": threading.Event(), "result": None, "error": None}
                self._in_flight = flight
                leader = True

        if not leader:
            flight["event"].wait()
            return flight["result"], flight["error"], True

        result: Optional[Dict[str, Any]] = None
        error: Optional[str] = None
        try:
            result = fn()
        except Exception as exc:
            traceback.print_exc()
            error = str(exc)
        finally:
            flight["result"] = result
            flight["error"] = error
            with self._lock:
                self._in_flight = None
            flight["event"].set()
        return result, error, False


REFRESH_FLIGHT = RefreshSingleFlight()


def _extract_hostname(host_value: Optional[str]) -> Optional[str]:
    if not host_value:
        return None
    raw = host_value.strip()
    if not raw:
        return None
    parsed = urllib.parse.urlsplit(f"//{raw}")
    return (parsed.hostname or "").lower() or None


def is_allowed_refresh_origin(
    origin: Optional[str],
    host_header: Optional[str],
    bound_host: str = "127.0.0.1",
) -> bool:
    """Validate Origin and Host headers for POST /api/refresh.
    Allows localhost, 127.0.0.1, ::1, same-host, or absent Origin.
    """
    req_host = _extract_hostname(host_header)
    allowed_hosts = set(LOOPBACK_HOSTS)
    if bound_host and bound_host not in ("0.0.0.0", "::"):
        allowed_hosts.add(bound_host.lower())

    if req_host is not None and req_host not in allowed_hosts:
        # Allow LAN/same-host access if server was explicitly bound to 0.0.0.0/::
        if bound_host not in ("0.0.0.0", "::"):
            return False

    if origin is None or origin.strip() == "":
        return True

    origin_clean = origin.strip()
    if origin_clean.lower() == "null":
        return False

    parsed = urllib.parse.urlsplit(origin_clean)
    if parsed.scheme not in ("http", "https"):
        return False
    origin_host = (parsed.hostname or "").lower()
    if not origin_host:
        return False

    if origin_host in LOOPBACK_HOSTS:
        return True
    if req_host and origin_host == req_host:
        return True
    return False


def _run_refresh_build() -> Dict[str, Any]:
    update_data.DATA_DIR.mkdir(parents=True, exist_ok=True)
    dataset = update_data.build_dataset(mode="full")
    update_data.write_json_atomic(update_data.JSON_OUT, dataset, minified=True)
    update_data.inject_into_html(dataset)
    return dataset


class DashboardHandler(http.server.BaseHTTPRequestHandler):
    def _is_loopback_server(self) -> bool:
        return bool(getattr(self.server, "is_loopback", False))

    def _bound_host(self) -> str:
        return str(getattr(self.server, "bound_host", "127.0.0.1"))

    def end_headers(self) -> None:
        self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
        if self._is_loopback_server():
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
            self.send_header("Access-Control-Allow-Headers", "Content-Type")
        super().end_headers()

    def _send_bytes(self, status: int, content_type: str, payload: bytes) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def _send_json(self, status: int, obj: Any) -> None:
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self._send_bytes(status, "application/json; charset=utf-8", body)

    def _normalized_path(self) -> Optional[str]:
        raw_path = urllib.parse.urlsplit(self.path).path
        decoded = urllib.parse.unquote(raw_path)
        if "\x00" in decoded or "\\" in decoded:
            return None
        parts = [p for p in decoded.split("/") if p]
        if any(p in (".", "..") for p in parts):
            return None
        return "/" + "/".join(parts)

    def do_OPTIONS(self) -> None:
        if self._is_loopback_server():
            self.send_response(204)
            self.send_header("Content-Length", "0")
            self.end_headers()
        else:
            self.send_error(405, "Method Not Allowed")

    def do_GET(self) -> None:
        norm = self._normalized_path()
        if norm is None:
            self._send_json(403, {"ok": False, "error": "Forbidden path"})
            return

        allowlist = {
            "/": (update_data.HTML_OUT, "text/html; charset=utf-8"),
            "/index.html": (update_data.HTML_OUT, "text/html; charset=utf-8"),
            "/data/latest_market_data.json": (update_data.JSON_OUT, "application/json; charset=utf-8"),
            "/api/latest": (update_data.JSON_OUT, "application/json; charset=utf-8"),
        }

        if norm == "/favicon.ico":
            self.send_response(204)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return

        entry = allowlist.get(norm)
        if entry is None:
            # Block .git/, *.py, tests/, scripts/, and any non-allowlisted asset without leaking existence
            self._send_json(404, {"ok": False, "error": "Not Found"})
            return

        file_path, content_type = entry
        if not file_path.exists() or not file_path.is_file():
            self._send_json(404, {"ok": False, "error": "Not Found"})
            return

        payload = file_path.read_bytes()
        self._send_bytes(200, content_type, payload)

    def do_POST(self) -> None:
        norm = self._normalized_path()
        if norm != "/api/refresh":
            self._send_json(404, {"ok": False, "error": "Not Found"})
            return

        origin = self.headers.get("Origin")
        host_header = self.headers.get("Host")
        if not is_allowed_refresh_origin(origin, host_header, bound_host=self._bound_host()):
            self._send_json(403, {"ok": False, "error": "Forbidden origin or host"})
            return

        dataset, err, coalesced = REFRESH_FLIGHT.execute(_run_refresh_build)
        if err is not None or dataset is None:
            self._send_json(500, {"ok": False, "error": err or "Unknown refresh error"})
            return

        self._send_json(200, {"ok": True, "coalesced": coalesced, "data": dataset})


class ReusableTCPServer(socketserver.ThreadingMixIn, socketserver.TCPServer):
    allow_reuse_address = True
    daemon_threads = True
    request_queue_size = 64

    def __init__(self, server_address, RequestHandlerClass, bind_and_activate: bool = True):
        host = str(server_address[0]).strip().lower()
        self.bound_host = host
        self.is_loopback = host in LOOPBACK_HOSTS
        super().__init__(server_address, RequestHandlerClass, bind_and_activate=bind_and_activate)


def main() -> None:
    parser = argparse.ArgumentParser(description="启动美股期权微观结构监控看板本地服务")
    parser.add_argument("--host", default="127.0.0.1", help="监听地址 (默认 127.0.0.1)")
    parser.add_argument("--port", type=int, default=8765, help="监听端口 (默认 8765)")
    args = parser.parse_args()

    with ReusableTCPServer((args.host, args.port), DashboardHandler) as httpd:
        print(f"美股期权微观结构监控看板已启动: http://{args.host}:{args.port}")
        print(f"CORS 回环模式: {'enabled' if httpd.is_loopback else 'disabled (non-loopback bind)'}")
        try:
            httpd.serve_forever()
        except KeyboardInterrupt:
            print("\n服务已停止。")


if __name__ == "__main__":
    main()

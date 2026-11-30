#!/usr/bin/env python3
"""Egress proxy for the agent network of this harness: HTTPS CONNECT, logged.

Copied from changes/3_fcs2_ale_valbudget, where it allowed Anthropic hosts only. Here the agents work on an open
research problem and are meant to be online, so the allow-list is "*" (every host). The proxy still is the only route
out of the internal docker network, so every connection is recorded (time, peer, host) for the per-iteration
archive. Only port 443 is forwarded, and never to a private, loopback, link-local or otherwise non-public address
(so the agents cannot reach this machine's or the local network's services through the proxy).

usage: proxy.py <port> <log.jsonl> <suffix>|* [<suffix> ...]
"""
import asyncio, ipaddress, json, socket, sys, time

PORT, LOG, ALLOW = int(sys.argv[1]), sys.argv[2], tuple(s.lower() for s in sys.argv[3:])


def allowed(host):
    if "*" in ALLOW:
        return True
    host = host.lower().rstrip(".")
    return any(host == s or host.endswith("." + s) for s in ALLOW)


def record(**kw):
    with open(LOG, "a") as o:
        o.write(json.dumps({"t": round(time.time(), 1), **kw}) + "\n")


async def pipe(r, w):
    try:
        while data := await r.read(65536):
            w.write(data)
            await w.drain()
    except (ConnectionError, asyncio.CancelledError):
        pass
    finally:
        w.close()


async def public_target(host):
    """True if every address `host` resolves to is a global (public) address."""
    try:
        infos = await asyncio.get_running_loop().getaddrinfo(host, 443, type=socket.SOCK_STREAM)
    except OSError:
        return False
    addrs = {ipaddress.ip_address(i[4][0].split("%")[0]) for i in infos}
    return bool(addrs) and all(a.is_global for a in addrs)


async def handle(cr, cw):
    peer = cw.get_extra_info("peername")
    try:
        head = await asyncio.wait_for(cr.readuntil(b"\r\n\r\n"), 30)
    except Exception:
        cw.close()
        return
    line = head.split(b"\r\n", 1)[0].decode("latin-1")
    parts = line.split()
    if len(parts) != 3 or parts[0] != "CONNECT":
        record(peer=str(peer), req=line[:200], ok=False, why="not CONNECT")
        cw.write(b"HTTP/1.1 403 Forbidden\r\nContent-Length: 0\r\n\r\n")
        await cw.drain()
        cw.close()
        return
    host, _, port = parts[1].rpartition(":")
    if not allowed(host) or port != "443" or not await public_target(host):
        record(peer=str(peer), host=host, port=port, ok=False, why="not allow-listed, not 443 or not a public address")
        cw.write(b"HTTP/1.1 403 Forbidden\r\nContent-Length: 0\r\n\r\n")
        await cw.drain()
        cw.close()
        return
    try:
        ur, uw = await asyncio.wait_for(asyncio.open_connection(host, 443), 30)
    except Exception as e:
        record(peer=str(peer), host=host, ok=False, why=f"upstream: {type(e).__name__}")
        cw.write(b"HTTP/1.1 502 Bad Gateway\r\nContent-Length: 0\r\n\r\n")
        await cw.drain()
        cw.close()
        return
    record(peer=str(peer), host=host, ok=True)
    cw.write(b"HTTP/1.1 200 Connection Established\r\n\r\n")
    await cw.drain()
    await asyncio.gather(pipe(cr, uw), pipe(ur, cw))


async def main():
    server = await asyncio.start_server(handle, "0.0.0.0", PORT)
    record(event="start", port=PORT, allow=ALLOW)
    async with server:
        await server.serve_forever()


if __name__ == "__main__":
    asyncio.run(main())

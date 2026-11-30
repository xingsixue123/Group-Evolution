"""mitmproxy addon of the construction tasks. Runs inside the proxy container only;
agents never see this file.

Policy: every public host is allowed, except
1. any URL (host, path or query, case-insensitive) containing a blacklisted substring (config.json
   network.blacklist.url_substrings): the task's own benchmark repository and its forks and mirrors, and the paper;
2. blacklisted hosts (network.blacklist.hosts): the benchmark's web site;
3. a text response whose body contains a blacklisted substring (network.blacklist.body_substrings), e.g. a code
   search result that embeds the repository's files.
Only HTTPS to port 443 of public addresses (no private, loopback or link-local targets).
The model API hosts (mitmproxy option ignore_hosts) are tunnelled without decryption. Blocked requests get
HTTP 403 with a neutral message. Every request is logged as one JSON line in /log/proxy.jsonl.
"""
import ipaddress, json, os, socket, time

from mitmproxy import ctx, http

CONF = json.load(open(os.environ.get("BLACKLIST_FILE", "/conf/blacklist.json")))
URLS = [s.lower() for s in CONF.get("url_substrings", [])]
HOSTS = [h.lower() for h in CONF.get("hosts", [])]
BODY = [s.lower() for s in CONF.get("body_substrings", [])]
LOG = os.environ.get("PROXY_LOG", "/log/proxy.jsonl")
MSG = b"Blocked by this run's network policy.\n"
TEXT = ("text/", "application/json", "application/xml", "application/javascript", "application/x-javascript",
        "application/xhtml", "application/atom", "application/rss", "application/ld+json")


def record(**kw):
    with open(LOG, "a") as o:
        o.write(json.dumps({"t": round(time.time(), 1), **kw}) + "\n")


def public(host):
    try:
        infos = socket.getaddrinfo(host, 443, type=socket.SOCK_STREAM)
    except OSError:
        return False
    addrs = {ipaddress.ip_address(i[4][0].split("%")[0]) for i in infos}
    return bool(addrs) and all(a.is_global for a in addrs)


def host_blocked(host):
    h = (host or "").lower().rstrip(".")
    return any(h == b or h.endswith("." + b) for b in HOSTS)


def deny(flow, why):
    flow.response = http.Response.make(403, MSG, {"Content-Type": "text/plain"})
    record(peer=str(flow.client_conn.peername), host=flow.request.host, path=flow.request.path[:300],
           ok=False, why=why)


class Blacklist:
    def http_connect(self, flow: http.HTTPFlow):
        host, port = flow.request.host, flow.request.port
        if port != 443 or not public(host):
            deny(flow, "not 443 or not a public address")
        elif host_blocked(host):
            deny(flow, "blacklisted host")
        else:
            record(peer=str(flow.client_conn.peername), host=host, ok=True, kind="connect")

    def request(self, flow: http.HTTPFlow):
        if flow.response is not None:
            return
        if flow.request.scheme != "https":
            return deny(flow, "plain http")
        url = flow.request.pretty_url.lower()
        if host_blocked(flow.request.pretty_host):
            return deny(flow, "blacklisted host")
        hit = next((s for s in URLS if s in url), None)
        if hit:
            return deny(flow, "blacklisted url")

    def response(self, flow: http.HTTPFlow):
        r = flow.response
        if r is None or r.status_code == 403 and r.content == MSG:
            return
        ctype = (r.headers.get("content-type") or "").lower()
        if BODY and ctype.startswith(TEXT) and r.raw_content is not None:
            body = (r.get_text(strict=False) or "").lower()
            if any(s in body for s in BODY):
                flow.response = http.Response.make(403, MSG, {"Content-Type": "text/plain"})
                return record(peer=str(flow.client_conn.peername), host=flow.request.host,
                              path=flow.request.path[:300], ok=False, why="blacklisted content")
        record(peer=str(flow.client_conn.peername), host=flow.request.host, path=flow.request.path[:300],
               ok=True, status=r.status_code)


addons = [Blacklist()]

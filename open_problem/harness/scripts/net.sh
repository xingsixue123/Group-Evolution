#!/usr/bin/env bash
# (network names come from config.json: msw-*)
# Create the two agent networks and their proxies (idempotent). Run under `sg docker`.
# Each network is docker --internal (no route out); its only exit is a proxy container on it and on the default
# bridge, running scripts/proxy.py (HTTPS CONNECT to public port 443 only, every request logged):
#   network     (worker):  allow-list "*"          -> any public host
#   audit_network (auditor): Anthropic hosts only   -> the auditor builds the worker's code, which must not get internet
set -euo pipefail
set -f   # the allow-list may be "*": never let the shell expand it into file names
C=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$C/logs/proxy"
for KEY in network audit_network; do
  read -r NET PROXY IMG PORT ALLOW < <(python3 -I -c "
import json; n=json.load(open('$C/config.json'))['$KEY']
print(n['name'], n['proxy_container'], n['proxy_image'], n['port'], ' '.join(n['allow']))")
  LOGF=$([ "$KEY" = network ] && echo proxy.jsonl || echo proxy_audit.jsonl)
  docker network inspect "$NET" >/dev/null 2>&1 || docker network create --internal "$NET" >/dev/null
  if ! docker ps --format '{{.Names}}' | grep -qx "$PROXY"; then
    docker rm -f "$PROXY" >/dev/null 2>&1 || true
    docker run -d --name "$PROXY" --restart unless-stopped --user "$(id -u):$(id -g)" \
      -v "$C/scripts/proxy.py:/proxy.py:ro" -v "$C/logs/proxy:/log" \
      "$IMG" python3 -I /proxy.py "$PORT" "/log/$LOGF" $ALLOW >/dev/null
    docker network connect --alias "$PROXY" "$NET" "$PROXY"
  fi
  echo "network $NET, proxy $PROXY on port $PORT, allow: $ALLOW"
done

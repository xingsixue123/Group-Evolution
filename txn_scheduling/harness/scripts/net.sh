#!/usr/bin/env bash
# Create the two agent networks and their proxies (idempotent). Run under `sg docker`. (The construction tasks add
# a blacklist proxy.)
# Each network is docker --internal (no route out); its only exit is a proxy container on it and on the default
# bridge:
#   network (worker):
#     - theorem and solver tasks: scripts/proxy.py, HTTPS CONNECT to the model API hosts only;
#     - construction tasks (config network.mitm): mitmproxy with scripts/mitm_blacklist.py: every public host except
#       the blacklist (config network.blacklist), HTTPS decrypted with this experiment's own CA (logs/mitm/conf),
#       the model API hosts (network.passthrough_hosts) tunnelled without decryption. The CA certificate and a bundle
#       (the pool image's system CAs plus this CA) are written to logs/mitm/ca/ for the agents' containers.
#   audit_network (side and helper sessions): scripts/proxy.py, Anthropic hosts only.
set -euo pipefail
set -f   # the allow-list may be "*": never let the shell expand it into file names
C=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$C/logs/proxy"
for KEY in network audit_network; do
  read -r NET PROXY IMG PORT MITM ALLOW < <(python3 -I -c "
import json; n=json.load(open('$C/config.json'))['$KEY']
print(n['name'], n['proxy_container'], n['proxy_image'], n['port'], 1 if n.get('mitm') else 0, ' '.join(n['allow']))")
  LOGF=$([ "$KEY" = network ] && echo proxy.jsonl || echo proxy_audit.jsonl)
  # explicit small subnets (config subnet): docker's predefined address pools on this machine are
  # used up by the other experiments' networks ( "all predefined address pools have been fully subnetted").
  SUBNET=$(python3 -I -c "import json; print(json.load(open('$C/config.json'))['$KEY'].get('subnet', ''))")
  docker network inspect "$NET" >/dev/null 2>&1 || docker network create --internal ${SUBNET:+--subnet "$SUBNET"} "$NET" >/dev/null
  CONF="$C/logs/mitm/conf"; CA="$C/logs/mitm/ca"
  if [ "$MITM" = 1 ]; then
    mkdir -p "$CONF" "$CA"
    python3 -I -c "import json; n=json.load(open('$C/config.json'))['$KEY']; json.dump(n['blacklist'], open('$CONF/blacklist.json', 'w'), indent=1)"
  fi
  if [ "$MITM" = 1 ] && [ ! -s "$CONF/mitmproxy-ca-cert.pem" ]; then
    docker rm -f "$PROXY" >/dev/null 2>&1 || true   # its CA directory is gone (e.g. the experiment was regenerated)
  fi
  # A running proxy whose log directory was replaced (the experiment was regenerated, logs/ recreated) still holds the
  # old, deleted directory: every connection then fails when it is logged. Recreate such a proxy.
  if docker ps --format '{{.Names}}' | grep -qx "$PROXY" \
     && ! docker exec "$PROXY" sh -c 'touch /log/.probe && rm -f /log/.probe' >/dev/null 2>&1; then
    echo "proxy $PROXY cannot write its log directory: recreating it"
    docker rm -f "$PROXY" >/dev/null 2>&1 || true
  fi
  # a running proxy started with another allow-list (for example the online smoke before an offline run) would
  # keep that list, since proxy.py takes it as arguments at start. Recreate it when its arguments differ from config.
  if [ "$MITM" = 0 ] && docker ps --format '{{.Names}}' | grep -qx "$PROXY" \
     && [ "$(docker inspect -f '{{join .Args " "}}' "$PROXY" 2>/dev/null)" != "-I /proxy.py $PORT /log/$LOGF $ALLOW" ]; then
    echo "proxy $PROXY runs with another allow-list: recreating it"
    docker rm -f "$PROXY" >/dev/null 2>&1 || true
  fi
  if ! docker ps --format '{{.Names}}' | grep -qx "$PROXY"; then
    docker rm -f "$PROXY" >/dev/null 2>&1 || true
    if [ "$MITM" = 1 ]; then
      IGN=$(python3 -I -c "import json, re; n=json.load(open('$C/config.json'))['$KEY']; print('|'.join(re.escape(h) for h in n['passthrough_hosts']))")
      docker run -d --name "$PROXY" --restart unless-stopped --user "$(id -u):$(id -g)" -e HOME=/conf \
        -e PROXY_LOG="/log/$LOGF" -v "$C/scripts/mitm_blacklist.py:/addon.py:ro" -v "$CONF:/conf" -v "$C/logs/proxy:/log" \
        "$IMG" mitmdump --mode regular --listen-port "$PORT" --set confdir=/conf \
        --set "ignore_hosts=^(.+\.)?($IGN)(:[0-9]+)?$" --set stream_large_bodies=50m --set block_global=false \
        -s /addon.py -q >/dev/null
    else
      docker run -d --name "$PROXY" --restart unless-stopped --user "$(id -u):$(id -g)" \
        -v "$C/scripts/proxy.py:/proxy.py:ro" -v "$C/logs/proxy:/log" \
        "$IMG" python3 -I /proxy.py "$PORT" "/log/$LOGF" $ALLOW >/dev/null
    fi
    docker network connect --alias "$PROXY" "$NET" "$PROXY"
  fi
  if [ "$MITM" = 1 ]; then
    for i in $(seq 60); do [ -s "$CONF/mitmproxy-ca-cert.pem" ] && break; sleep 1; done
    [ -s "$CONF/mitmproxy-ca-cert.pem" ] || { echo "mitmproxy wrote no CA certificate to $CONF"; exit 1; }
    cp "$CONF/mitmproxy-ca-cert.pem" "$CA/ca-cert.pem"
    POOL_IMG=$(python3 -I -c "import json; print(json.load(open('$C/config.json'))['image'])")
    docker run --rm --network none --entrypoint cat "$POOL_IMG" /etc/ssl/certs/ca-certificates.crt > "$CA/bundle.pem.new"
    [ -s "$CA/bundle.pem.new" ] || { echo "no system CA bundle in $POOL_IMG"; exit 1; }
    cat "$CA/ca-cert.pem" >> "$CA/bundle.pem.new" && mv "$CA/bundle.pem.new" "$CA/bundle.pem"
    echo "network $NET, blacklist proxy $PROXY (mitmproxy) on port $PORT; CA in $CA"
  else
    echo "network $NET, proxy $PROXY on port $PORT, allow: $ALLOW"
  fi
done

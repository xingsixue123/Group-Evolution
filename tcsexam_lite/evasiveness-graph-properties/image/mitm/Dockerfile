# Egress proxy image of the construction tasks (operator side; agents never run it).
# mitmproxy decrypts the agents' HTTPS so that scripts/mitm_blacklist.py can refuse blacklisted URLs (the task's own
# benchmark repository, site and paper) on every host; the model API is passed through without decryption.
FROM python:3.12-slim
RUN pip install --no-cache-dir mitmproxy==11.0.2
USER 65534:65534
ENTRYPOINT []

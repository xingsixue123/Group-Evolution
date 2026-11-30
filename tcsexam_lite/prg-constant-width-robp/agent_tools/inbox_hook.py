#!/usr/bin/env python3
"""PostToolUse hook (main sessions), run after every tool call:
1. delivers new messages from the harness (/opt/broker/out/inbox/NNNNNN.md) next to the result of the tool call that
   just finished; delivered messages are recorded in /opt/broker/mark/delivered.json;
2. when /workspace/NOTES.md has changed: checks its size against the cap and its entries against the notes format
   (a lint adapted from CORAL's notes lint, `coral/template/skills/create-notes/scripts/lint.py`, Apache-2.0:
   statuses confirmed / refuted / untested; `confirmed` needs a merged PR as evidence; `refuted` needs a scope).
Standard library only."""
import hashlib, json, os, re, sys

INBOX, MARK_DIR = "/opt/broker/out/inbox", "/opt/broker/mark"
MARK, LINT_MARK = os.path.join(MARK_DIR, "delivered.json"), os.path.join(MARK_DIR, "notes_lint.json")
MERGED = "/opt/broker/out/merged.json"
NOTES = "/workspace/NOTES.md"
CAP = int(os.environ.get("GEVO_NOTES_CAP", "49152"))
LIMIT = 7500


def load(p, default):
    try:
        return json.load(open(p))
    except (OSError, ValueError):
        return default


def save(p, obj):
    tmp = p + ".tmp"
    json.dump(obj, open(tmp, "w"))
    os.replace(tmp, p)


def lint_notes(text, merged):
    """Problems with the notes format. An entry is a `### ` section with a `status:` line."""
    out = []
    for sec in re.split(r"(?m)^### ", text)[1:]:
        title = sec.splitlines()[0].strip()[:80] if sec.strip() else "?"
        m = re.search(r"(?mi)^\s*status:\s*(\S+)", sec)
        if not m:
            continue
        st = m.group(1).lower().strip("`*")
        if st not in ("confirmed", "refuted", "untested"):
            out.append(f"'{title}': status must be confirmed, refuted or untested (got {st})")
            continue
        ev = re.search(r"(?mi)^\s*evidence:\s*(.+)$", sec)
        if st == "confirmed":
            ids = re.findall(r"\bP\d{4}\b", ev.group(1)) if ev else []
            if not any(i in merged for i in ids):
                out.append(f"'{title}': `status: confirmed` needs `evidence:` naming a MERGED pool PR (a result you "
                           "checked yourself is `untested`, or CHECKED in the claim vocabulary)")
        if st == "refuted":
            if not ev:
                out.append(f"'{title}': `status: refuted` needs `evidence:` (a PR, gate report or compiled evidence)")
            if not re.search(r"(?mi)^\s*scope:\s*\S", sec):
                out.append(f"'{title}': `status: refuted` needs `scope:` (exactly what the failure rules out, and what "
                           "it does not)")
    return out


def notes_check():
    try:
        st = os.stat(NOTES)
    except OSError:
        return None
    data = open(NOTES, "rb").read()
    h = hashlib.sha256(data).hexdigest()
    mark = load(LINT_MARK, {})
    if mark.get("hash") == h:
        return None
    save(LINT_MARK, {"hash": h})
    msgs = []
    if st.st_size > CAP:
        msgs.append(f"/workspace/NOTES.md is {st.st_size} bytes, over the cap of {CAP} bytes. Shorten it now: keep "
                    "what your later self needs (current plan, verified results, refuted routes with their scope), "
                    "move details to separate files in /workspace if you must keep them. Writes that make it longer "
                    "are refused.")
    merged = set(load(MERGED, []))
    lint = lint_notes(data.decode(errors="replace"), merged)
    if lint:
        msgs.append("NOTES.md format problems (see 'Notes format' in /materials/GROUP_PROTOCOL.md):\n- "
                    + "\n- ".join(lint[:12]))
    return "\n\n".join(msgs) if msgs else None


def main():
    try:
        sys.stdin.read()
    except Exception:
        pass
    os.makedirs(MARK_DIR, exist_ok=True)
    done = int(load(MARK, {}).get("seq", 0) or 0)
    try:
        new = sorted(f for f in os.listdir(INBOX) if f.endswith(".md") and f[:6].isdigit() and int(f[:6]) > done)
    except OSError:
        new = []
    parts, last, size = [], done, 0
    for f in new:
        t = open(os.path.join(INBOX, f), errors="replace").read()
        if parts and size + len(t) > LIMIT:
            break
        if len(t) > LIMIT:
            t = t[:LIMIT] + f"\n[... message truncated; the full text is /opt/broker/out/inbox/{f}]"
        parts.append(t)
        size += len(t)
        last = int(f[:6])
    if parts:
        save(MARK, {"seq": last})
    more = len(new) - len(parts)
    notes = notes_check()
    if not parts and not notes:
        return 0
    text = ""
    if parts:
        text = ("=== Messages from the harness (they arrived while you were working) ===\n\n"
                + "\n\n---\n\n".join(parts)
                + (f"\n\n({more} more message(s) will follow after your next tool call.)" if more else ""))
    if notes:
        text += ("\n\n" if text else "") + "=== Note from the harness ===\n" + notes
    print(json.dumps({"hookSpecificOutput": {"hookEventName": "PostToolUse", "additionalContext": text}}))
    return 0


if __name__ == "__main__":
    sys.exit(main())

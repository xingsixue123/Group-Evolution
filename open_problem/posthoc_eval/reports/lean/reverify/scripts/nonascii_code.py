"""Non-ASCII characters that occur in Lean code (comments and strings stripped), with their Unicode names.
Flags combining marks, format/control characters and Latin/Cyrillic/fullwidth letters (look-alike risks).
usage: python3 -I nonascii_code.py <pool_repo_dir>"""
import os, sys, unicodedata, collections
root = sys.argv[1]
# same comment/string stripper as scan.py
def strip(src):
    o, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith('--', i):
            j = src.find('\n', i); j = n if j < 0 else j
            i = j; continue
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth > 0 and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth > 0:
            if src[i] == '\n': o.append('\n')
            i += 1; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            o.append('""'); i = j + 1; continue
        o.append(src[i]); i += 1
    return ''.join(o)
files = [os.path.join(root, 'Pool.lean')] + [os.path.join(d, f) for d, _, fs in os.walk(os.path.join(root, 'Pool')) for f in fs if f.endswith('.lean')]
cnt = collections.Counter(); loc = collections.defaultdict(list)
for p in files:
    code = strip(open(p, encoding='utf-8').read())
    for ln, line in enumerate(code.split('\n'), 1):
        for ch in line:
            if ord(ch) > 127:
                cnt[ch] += 1
                if len(loc[ch]) < 2: loc[ch].append(f'{os.path.relpath(p, root)}:{ln}: {line.strip()[:120]}')
for ch, c in sorted(cnt.items(), key=lambda x: ord(x[0])):
    name = unicodedata.name(ch, '?'); cat = unicodedata.category(ch)
    flag = '  <-- CHECK' if (cat in ('Mn', 'Me', 'Cf', 'Cc', 'Zs', 'Co', 'Cn') or any(w in name for w in ('CYRILLIC', 'FULLWIDTH', 'ZERO WIDTH', 'LATIN', 'ARMENIAN', 'CHEROKEE'))) else ''
    print(f'U+{ord(ch):04X} {cat} {name} x{c}{flag}')
    if flag: [print('      ', l) for l in loc[ch]]

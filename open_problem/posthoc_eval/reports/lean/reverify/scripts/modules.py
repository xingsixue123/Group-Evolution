"""Compute the Pool module closure from Pool.lean and compare with the files on disk.
usage: python3 -I modules.py <pool_repo_dir> <out_json>"""
import os, re, sys, json
root, out = sys.argv[1], sys.argv[2]
def mod2path(m): return os.path.join(root, *m.split('.')) + '.lean'
def imports(path):
    res = []
    with open(path, encoding='utf-8') as f:
        txt = f.read()
    # strip block comments and line comments before the first non-import command
    txt2 = re.sub(r'/-.*?-/', '', txt, flags=re.S)
    for line in txt2.split('\n'):
        s = line.split('--')[0].strip()
        if not s: continue
        if s.startswith('import '):
            res += s[len('import '):].split()
        elif s.startswith('module') or s.startswith('prelude'):
            res.append('#HEADER:' + s)
        else:
            break
    return res
top = imports(os.path.join(root, 'Pool.lean'))
seen, order, todo, ext, headers = set(), [], list(top), set(), {}
while todo:
    m = todo.pop()
    if m.startswith('#HEADER'): continue
    if not m.startswith('Pool'):
        ext.add(m); continue
    if m in seen: continue
    seen.add(m); order.append(m)
    p = mod2path(m)
    if not os.path.exists(p):
        print('MISSING', m); continue
    ims = imports(p)
    for i in ims:
        if i.startswith('#HEADER'): headers[m] = i
    todo += ims
files = set()
for d, _, fs in os.walk(os.path.join(root, 'Pool')):
    for f in fs:
        if f.endswith('.lean'):
            rel = os.path.relpath(os.path.join(d, f), root)[:-5].replace(os.sep, '.')
            files.add(rel)
other = sorted(f for f in os.listdir(root) if f.endswith('.lean'))
print('Pool.lean direct imports:', len(top))
print('closure (Pool.*):', len(seen))
print('external imports reached:', sorted(ext))
print('files on disk under Pool/:', len(files))
print('on disk but not in closure:', sorted(files - seen))
print('in closure but not on disk:', sorted(seen - files))
print('top-level .lean files:', other)
print('module/prelude headers:', headers)
json.dump({'top': top, 'closure': sorted(seen), 'external': sorted(ext), 'unimported': sorted(files - seen)}, open(out, 'w'), indent=1)

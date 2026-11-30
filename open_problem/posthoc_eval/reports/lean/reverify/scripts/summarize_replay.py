"""Summarize per-module replay results written by replay_all.sh.
usage: python3 -I summarize_replay.py <modules.txt> <replay_outdir> <out.json>"""
import json, os, sys
mods = [m for m in open(sys.argv[1]).read().split() if m]
d = sys.argv[2]
res, ok, bad, const_total = {}, 0, [], 0
for m in mods:
    p = os.path.join(d, m + '.out')
    if not os.path.exists(p):
        res[m] = {'ok': False, 'error': 'no result file'}; bad.append(m); continue
    lines = open(p, encoding='utf-8', errors='replace').read().split('\n')
    head = lines[0].split('\t')
    js = [json.loads(l) for l in lines[1:] if l.startswith('{')]
    rec = {'exit': int(head[1]), 'wall': head[2], 'checker': js, 'other_output': [l for l in lines[1:] if l.strip() and not l.startswith('{')][:5]}
    j = next((x for x in js if x.get('replay') == m), None)
    rec['ok'] = bool(j and j.get('ok') is True and rec['exit'] == 0)
    rec['constants'] = j.get('constants') if j else None
    if rec['ok']:
        ok += 1; const_total += rec['constants'] or 0
    else:
        bad.append(m)
    res[m] = rec
print(f'modules {len(mods)}  ok {ok}  failed {len(bad)}  constants replayed {const_total}')
print('failed:', bad[:20])
print('modules with 0 constants:', [m for m in mods if res[m].get('constants') == 0])
print('modules with extra output:', [m for m in mods if res[m].get('other_output')][:10])
json.dump({'modules': len(mods), 'ok': ok, 'failed': bad, 'constants_replayed': const_total,
           'per_module': {m: {'ok': r['ok'], 'constants': r.get('constants'), 'wall': r.get('wall'),
                              **({'error': r.get('error') or r.get('checker')} if not r['ok'] else {})}
                          for m, r in res.items()}}, open(sys.argv[3], 'w'), indent=1)

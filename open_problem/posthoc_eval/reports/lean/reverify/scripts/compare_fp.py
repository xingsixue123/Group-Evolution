"""Compare the trusted checker's --fingerprints output with the harness ledger.
usage: python3 -I compare_fp.py <ledger.json> <fingerprints.jsonl> <out.json>"""
import json, sys, collections
led = json.load(open(sys.argv[1]))['consts']
fp = {}
mods = {}
for line in open(sys.argv[2], encoding='utf-8'):
    line = line.strip()
    if not line.startswith('{'): continue
    j = json.loads(line)
    if 'fp' in j:
        fp[j['fp']] = (j['type_hash'], j['value_hash']); mods[j['fp']] = j['module']
    elif 'error' in j: print('checker error:', j)
    elif j.get('done'): print('checker done, count', j.get('count'))
res = {'ledger_consts': len(led), 'checker_consts': len(fp), 'match': 0, 'type_mismatch': [], 'value_mismatch': [],
       'in_ledger_not_checker': [], 'in_checker_not_ledger': []}
for n, v in led.items():
    if n not in fp: res['in_ledger_not_checker'].append(n); continue
    th, vh = fp[n]
    ok = True
    if str(v['type_hash']) != str(th): res['type_mismatch'].append((n, v['type_hash'], th)); ok = False
    if str(v['value_hash']) != str(vh): res['value_mismatch'].append((n, v['value_hash'], vh)); ok = False
    if ok: res['match'] += 1
res['in_checker_not_ledger'] = sorted(set(fp) - set(led))
p1 = sorted(n for n in led if n.startswith('Pool.P0001.'))
res['P0001'] = {'ledger': len(p1), 'match': sum(1 for n in p1 if n in fp and str(led[n]['type_hash']) == str(fp[n][0]) and str(led[n]['value_hash']) == str(fp[n][1]))}
for k in ('type_mismatch', 'value_mismatch', 'in_ledger_not_checker', 'in_checker_not_ledger'):
    print(k, len(res[k]), res[k][:10])
print('ledger', res['ledger_consts'], 'checker', res['checker_consts'], 'match', res['match'], 'P0001', res['P0001'])
json.dump(res, open(sys.argv[3], 'w'), indent=1, ensure_ascii=False)

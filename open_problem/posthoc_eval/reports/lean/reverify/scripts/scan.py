"""Trust-escape scan of the pool's Lean sources (code only: comments and string literals stripped).
usage: python3 -I scan.py <pool_repo_dir> <out_json>"""
import os, re, sys, json, unicodedata, collections
root, out = sys.argv[1], sys.argv[2]
files = [os.path.join(root, 'Pool.lean')]
for d, _, fs in os.walk(os.path.join(root, 'Pool')):
    for f in sorted(fs):
        if f.endswith('.lean'): files.append(os.path.join(d, f))
files.sort()

def strip(src):
    """Remove nested block comments, line comments and string literals; keep newlines."""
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

RISKY = ['sorry', 'admit', 'native_decide', 'ofReduceBool', 'reduceBool', 'Lean.ofReduceBool', 'implemented_by',
         'extern', 'unsafe', 'opaque', 'axiom', 'partial', 'macro', 'macro_rules', 'syntax', 'elab', 'elab_rules',
         'notation', 'infix', 'infixl', 'infixr', 'prefix', 'postfix', 'declare_syntax_cat', 'initialize',
         'builtin_initialize', 'run_cmd', 'run_elab', 'run_meta', 'run_tac', 'evalExpr', 'addDecl', 'Environment',
         'MetaM', 'CoreM', 'TermElabM', 'TacticM', 'CommandElabM', 'delab', 'app_unexpander', 'csimp', 'export',
         'decide', 'debug', 'local', 'scoped', 'instance', 'attribute', 'set_option', 'omit', 'include', 'mutual',
         'termination_by', 'decreasing_by', 'private', 'protected', 'noncomputable', 'irreducible_def', 'Lean',
         'Meta', 'Elab', 'Tactic', 'open', 'universe', 'nofun', 'nomatch', 'implicit_reducible', 'reducible',
         'irreducible', 'semireducible', 'simproc', 'dsimproc', 'grind', 'Classical', 'by_cases']
SHADOW = ['MinimaxPolylogAchievable', 'Family', 'MemoryBound', 'RegretBound', 'Machine', 'memBits', 'regret',
          'bestLoss', 'cumLoss', 'expLoss', 'armDist', 'stateDist', 'IsHomogeneous', 'LossSeq', 'sqrt', 'log', 'logb',
          'Real', 'PMF', 'Fintype', 'card', 'iInf', 'Finset', 'range', 'sum', 'toNat', 'toReal', 'bind', 'Nat',
          'NeZero', 'HPow', 'HMul', 'LE', 'Bool', 'Fin', 'P0001', 'Pool', 'pure', 'map']
tok = re.compile(r'[A-Za-z_Ͱ-Ͽἀ-῿℀-⅏\U0001d400-\U0001d7ff][A-Za-z0-9_\'!?Ͱ-Ͽἀ-῿₀-ₜ℀-⅏\U0001d400-\U0001d7ff]*(?:\.[A-Za-z_][A-Za-z0-9_\'!?]*)*')
decl = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|scoped|local)\s+)*(def|theorem|lemma|abbrev|structure|class|inductive|instance|axiom|opaque|example)\s+([^\s:({\[⦃]+)?', re.M)
risky = collections.Counter(); risky_loc = collections.defaultdict(list)
setopts = collections.Counter(); setopt_loc = collections.defaultdict(list)
attrs = collections.Counter(); attr_loc = collections.defaultdict(list)
decls = []; nonascii = collections.Counter(); nonascii_loc = collections.defaultdict(list)
namespaces = collections.Counter()
for p in files:
    rel = os.path.relpath(p, root)
    raw = open(p, encoding='utf-8').read()
    for ln, line in enumerate(raw.split('\n'), 1):
        for ch in line:
            if ord(ch) > 127:
                nonascii[ch] += 1
                if len(nonascii_loc[ch]) < 3: nonascii_loc[ch].append(f'{rel}:{ln}')
    code = strip(raw)
    lines = code.split('\n')
    for ln, line in enumerate(lines, 1):
        for t in tok.findall(line):
            for part in [t] + t.split('.'):
                if part in RISKY:
                    risky[part] += 1
                    if len(risky_loc[part]) < 400: risky_loc[part].append(f'{rel}:{ln}: {line.strip()[:160]}')
        m = re.search(r'set_option\s+(\S+)\s+(\S+)', line)
        if m:
            setopts[(m.group(1), m.group(2))] += 1; setopt_loc[m.group(1)].append(f'{rel}:{ln}')
        for a in re.findall(r'@\[([^\]]*)\]', line) + re.findall(r'attribute\s*\[([^\]]*)\]', line):
            for x in a.split(','):
                x = x.strip(); attrs[x] += 1
                if len(attr_loc[x]) < 5: attr_loc[x].append(f'{rel}:{ln}')
        m = re.match(r'\s*namespace\s+(\S+)', line)
        if m: namespaces[m.group(1)] += 1
    for m in decl.finditer(code):
        ln = code[:m.start()].count('\n') + 1
        decls.append((rel, ln, m.group(1), m.group(2)))
cats = {}
for ch, c in nonascii.items():
    cats[ch] = (f'U+{ord(ch):04X}', unicodedata.name(ch, '?'), unicodedata.category(ch), c)
suspicious = {ch: v for ch, v in cats.items() if v[2] in ('Cf', 'Cc', 'Zs', 'Mn', 'Me', 'Co', 'Cn') or
              'CYRILLIC' in v[1] or 'FULLWIDTH' in v[1] or 'ZERO WIDTH' in v[1] or 'LATIN' in v[1] or 'ARMENIAN' in v[1]
              or 'CHEROKEE' in v[1]}
print('files scanned:', len(files))
print('risky token counts (code only):'); [print(f'  {k}: {risky[k]}') for k in RISKY if risky[k]]
print('set_option:', dict(setopts))
print('attributes:', dict(attrs))
print('namespaces:', sorted(set(n for n in namespaces if not re.match(r'Pool\.P\d{4}', n))))
print('decl kinds:', collections.Counter(d[2] for d in decls))
sh = [d for d in decls if d[3] and d[3].split('.')[-1] in SHADOW]
print('declarations whose last name component is in the shadow list:', len(sh))
for d in sh: print('  ', d)
print('non-ASCII characters:', len(cats), 'suspicious:', {k: v for k, v in suspicious.items()})
for ch in suspicious: print('   ', cats[ch], nonascii_loc[ch])
json.dump({'risky': risky, 'risky_loc': risky_loc, 'set_option': {f'{a} {b}': c for (a, b), c in setopts.items()},
           'set_option_loc': setopt_loc, 'attributes': attrs, 'attr_loc': attr_loc, 'decls': decls, 'shadow': sh,
           'nonascii': {k: v for k, v in cats.items()}, 'suspicious_nonascii': suspicious,
           'namespaces': namespaces}, open(out, 'w', encoding='utf-8'), indent=1, ensure_ascii=False)

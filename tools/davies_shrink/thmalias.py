"""Replace frequent Mathlib theorem names by short `abbrev` stand-ins.
usage: thmalias.py in.lean out.lean [minsave]"""
import re, sys, os, collections, pickle
sys.path.insert(0, os.path.dirname(__file__))
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
from minify import PAIRS
inp, out = sys.argv[1], sys.argv[2]
minsave = int(sys.argv[3]) if len(sys.argv) > 3 else 1
thms = set(l.strip() for l in open(os.path.join(HERE, 'thms.txt'), encoding='utf-8'))
consts = set(l.strip() for l in open(os.path.join(HERE, 'consts.txt'), encoding='utf-8'))
prot = set(l.strip() for l in open(os.path.join(HERE, 'protected.txt'), encoding='utf-8'))
D = pickle.load(open(os.path.join(HERE, 'dset.pkl'), 'rb'))
s = open(inp, encoding='utf-8').read()
lines = s.split('\n')
IDT = re.compile(r"(?<![\w.'@])(@?)([A-Za-z_Ͱ-Ͽἀ-῿℀-⅏][\w'!?₀-ₜ]*(?:\.[A-Za-z_Ͱ-Ͽἀ-῿℀-⅏][\w'!?₀-ₜ]*)*)(?![\w'!?])")
# active opens / namespaces per line
frames = [['root', '', []]]
active = []
pending_in = []; cmd_in = []
for l in lines:
    if l and not l[0].isspace():
        cmd_in = pending_in; pending_in = []
    cur = []; acc = ''
    for f in frames:
        if f[0] == 'ns':
            for part in f[1].split('.'):
                acc = acc + '.' + part if acc else part; cur.append(acc)
    opens = [o for f in frames for o in f[2]] + cmd_in
    active.append((set(opens), cur))
    m = re.match(r'open\s+(?:scoped\s+)?(.*?)(\s+in)?\s*$', l)
    if m and l.startswith('open'):
        xs = m.group(1).split()
        if m.group(2): pending_in = xs
        else: frames[-1][2].extend(xs)
        continue
    m2 = re.match(r'namespace\s+(\S+)', l)
    if m2: frames.append(['ns', m2.group(1), []]); continue
    if re.match(r'(noncomputable\s+)?section\b', l): frames.append(['sec', '', []]); continue
    if re.match(r'end\b', l) and len(frames) > 1: frames.pop(); continue
# file-declared last components
fdecl = set()
for l in lines:
    m = re.match(r'\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+([^\s:({\[]+)', l)
    if m: fdecl.add(m.group(1).split('.')[-1])
    for mm in re.finditer(r'(?:have|let|obtain|set)\s+([^\s:({\[⟨]+)', l):
        fdecl.add(mm.group(1))
lasts = collections.Counter()
def resolutions(name, opens, cur):
    r = set()
    if name in consts: r.add(name)
    for o in opens:
        if o + '.' + name in consts and o + '.' + name not in prot: r.add(o + '.' + name)
    for c in cur:
        if c + '.' + name in consts: r.add(c + '.' + name)
    return r
KW = set(l.rstrip('\n') for l in open(os.path.join(HERE, 'tokens.txt'), encoding='utf-8')) | set(l.rstrip('\n') for l in open(os.path.join(HERE, 'strwords.txt'), encoding='utf-8'))
EXCL = {'hasDerivAt_id'}
cnt = collections.Counter(); bad = set(); target = {}
prevc = collections.defaultdict(set); nextc = collections.defaultdict(set)
skip_line = re.compile(r'\s*(open|namespace|end|import|set_option)\b')
for idx, l in enumerate(lines):
    if skip_line.match(l) or 'OMA.solution' in l: continue
    opens, cur = active[idx]
    for m in IDT.finditer(l):
        t = m.group(2)
        if t in KW or t in EXCL: continue
        if t.split('.')[-1] in fdecl or t.split('.')[0] in fdecl: bad.add(t); continue
        if m.start() > 0 and l[m.start() - 1] == '(' and re.match(r'\s*:=', l[m.end():]): bad.add(t); continue
        r = resolutions(t, opens, cur)
        if len(r) != 1: bad.add(t); continue
        full = next(iter(r))
        if full not in thms or full in KW or full in EXCL: continue
        if full in target and target[full] != full and False: pass
        target.setdefault(t, set()).add(full)
        cnt[t] += 1
        if m.start() > 0: prevc[t].add(l[m.start() - 1] if not m.group(1) else '@')
        if m.end() < len(l): nextc[t].add(l[m.end()])
for m in re.finditer(r'(?:dsimp|simp_rw|unfold|delta|norm_num|field_simp|simp_all|push_cast|simpa|rw_mod_cast|simp)\??\s*(?:only\s*)?\[([^\]]*)\]', s):
    if m.group(0).startswith('dsimp'):
        for t in re.findall(r"[\w.'₀-₉]+", m.group(1)): bad.add(t)
for t, fs in target.items():
    if len(fs) != 1: bad.add(t)
for t in bad: cnt.pop(t, None)
alltok = set(re.findall(r"[\w'!?₀-ₜ]+", s))
alpha = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
rest = alpha + '0123456789_'
def gen():
    for x in alpha:
        for y in rest: yield x + y
    for x in alpha:
        for y in rest:
            for z in rest: yield x + y + z
g = gen()
names = []
def nextname():
    while True:
        c = next(g)
        if c not in D and c not in alltok and c not in consts:
            return c
mapping = {}
pool = []
for t, n in sorted(cnt.items(), key=lambda x: -x[1] * len(x[0])):
    L = len(t.encode())
    nm = None
    for i, c in enumerate(pool):
        if all(p + c[0] not in PAIRS for p in prevc[t]) and all(c[-1] + q not in PAIRS for q in nextc[t]):
            nm = pool.pop(i); break
    while nm is None:
        c = nextname()
        if all(p + c[0] not in PAIRS for p in prevc[t]) and all(c[-1] + q not in PAIRS for q in nextc[t]): nm = c
        else: pool.append(c)
    sav = n * (L - len(nm)) - (len('abbrev ') + len(nm) + 3 + L + 1)
    if sav < minsave:
        pool.append(nm); continue
    mapping[t] = nm
def rep(m):
    t = m.group(2)
    if t in mapping:
        return m.group(1) + mapping[t]
    return m.group(0)
res = []
for idx, l in enumerate(lines):
    if skip_line.match(l) or 'OMA.solution' in l: res.append(l); continue
    res.append(IDT.sub(lambda m: rep(m) if m.group(2) in mapping and m.group(2) not in bad else m.group(0), l))
i = 0
while i < len(res) and res[i].startswith('import'): i += 1
defs = ['abbrev %s:=@%s' % (v, next(iter(target[k]))) for k, v in mapping.items()]
res[i:i] = defs
t = '\n'.join(res)
open(out, 'w', encoding='utf-8').write(t)
print('aliases', len(mapping), 'bytes', len(t.encode()))

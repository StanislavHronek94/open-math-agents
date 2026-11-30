"""Insert `open NS..` right after top-level `section` lines when NS causes no new ambiguity inside that section.
usage: nsopen.py in out NS1,NS2"""
import re, sys, os
sys.argv_saved = list(sys.argv)
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
inp, out, nss = sys.argv[1], sys.argv[2], sys.argv[3].split(',')
consts = set(l.strip() for l in open(os.path.join(HERE, 'consts.txt'), encoding='utf-8'))
prot = set(l.strip() for l in open(os.path.join(HERE, 'protected.txt'), encoding='utf-8'))
KW = set(l.rstrip('\n') for l in open(os.path.join(HERE, 'tokens.txt'), encoding='utf-8'))
lines = open(inp, encoding='utf-8').read().split('\n')
IDT = re.compile(r"(?<![\w.'])(@?)([A-Za-z_Ͱ-Ͽἀ-῿℀-⅏][\w'!?₀-ₜ]*(?:\.[A-Za-z_Ͱ-Ͽ][\w'!?₀-ₜ]*)*)")
frames = [['root', '', [], None]]
BASE = 3 if 'noncomputable section' in lines[:4] else 2
active = []; owner = []; fstack = []
pending_in = []; cmd_in = []
depth_sec = []  # index of top-level section line for each line
topsec = None
for idx, l in enumerate(lines):
    if l and not l[0].isspace():
        cmd_in = pending_in; pending_in = []
    cur = []; acc = ''
    for f in frames:
        if f[0] == 'ns':
            for part in f[1].split('.'):
                acc = acc + '.' + part if acc else part; cur.append(acc)
    opens = [o for f in frames for o in f[2]] + cmd_in
    active.append((set(opens), cur)); owner.append(tuple(fstack))
    m = re.match(r'open\s+(?:scoped\s+)?(.*?)(\s+in)?\s*$', l)
    if m and l.startswith('open'):
        xs = m.group(1).split()
        if m.group(2): pending_in = xs
        else: frames[-1][2].extend(xs)
        continue
    m2 = re.match(r'namespace\s+(\S+)', l)
    if m2: frames.append(['ns', m2.group(1), [], None]); fstack.append(idx); continue
    if re.match(r'(noncomputable\s+)?section\b', l):
        frames.append(['sec', '', [], None])
        if not (idx < 4 and l.startswith('noncomputable')): fstack.append(idx)
        if len(frames) == BASE:
            topsec = idx
        continue
    if re.match(r'end\b', l) and len(frames) > 1:
        frames.pop()
        if fstack: fstack.pop()
        if len(frames) < BASE: topsec = None
        continue
def resolves(t, opens, cur):
    if t in consts: return True
    for o in opens:
        if o + '.' + t in consts and o + '.' + t not in prot: return True
    for c in cur:
        if c + '.' + t in consts: return True
    return False
bad = {}
for idx, l in enumerate(lines):
    fs = owner[idx]
    if not fs: continue
    opens, cur = active[idx]
    for m in IDT.finditer(l):
        t = m.group(2)
        if '.' in t or t in KW: continue
        for ns in nss:
            if ns in opens: continue
            full = ns + '.' + t
            if full in consts and full not in prot and resolves(t, opens, cur):
                for s in fs: bad.setdefault(s, set()).add(ns)
res = []
ins = 0
parents = {}
for fs in owner:
    for i in range(len(fs)): parents[fs[i]] = fs[:i]
done = {}
for idx, l in enumerate(lines):
    res.append(l)
    if idx in parents:
        have = set()
        for p in parents[idx]: have |= done.get(p, set())
        ok = [n for n in nss if n not in bad.get(idx, set()) and n not in have and n not in active[idx + 1][0] if idx + 1 < len(lines)]
        done[idx] = set(ok)
        if ok: res.append('open ' + ' '.join(ok)); ins += 1
open(out, 'w', encoding='utf-8').write('\n'.join(res))
print('frames', len(parents), 'inserted', ins)

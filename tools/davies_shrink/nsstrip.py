"""Strip namespace prefixes NS. from qualified constant references, adding a global `open NS...`.
Tracks active opens per line.  usage: nsstrip.py in.lean out.lean NS1,NS2,..."""
import re, sys, os, collections
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
inp, out, nss = sys.argv[1], sys.argv[2], sys.argv[3].split(',')
consts = set(l.strip() for l in open(os.path.join(HERE, 'consts.txt'), encoding='utf-8'))
prot = set(l.strip() for l in open(os.path.join(HERE, 'protected.txt'), encoding='utf-8'))
s = open(inp, encoding='utf-8').read()
lines = s.split('\n')
IDT = re.compile(r"(?<![\w.'])(@?)([A-Za-z_Ͱ-Ͽἀ-῿℀-⅏][\w'!?₀-ₜ]*(?:\.[A-Za-z_Ͱ-Ͽ][\w'!?₀-ₜ]*)*)")
# file declared names (full, approximate): collect all tokens that are not consts -> local
# compute active scopes per line
frames = [('root', '', [])]
active = []
pending_in = []
cmd_in = []
for l in lines:
    if l and not l[0].isspace():
        cmd_in = pending_in; pending_in = []
    m = re.match(r'open\s+(?:scoped\s+)?(.*?)(\s+in)?\s*$', l)
    ns_chain = []
    for kind, name, _ in frames:
        if kind == 'ns':
            ns_chain.append(name)
    cur = []
    acc = ''
    for part in '.'.join(x for x in ns_chain if x).split('.') if ns_chain else []:
        acc = acc + '.' + part if acc else part
        cur.append(acc)
    opens = [o for f in frames for o in f[2]] + cmd_in
    active.append((set(opens), cur))
    if m and l.startswith('open'):
        xs = m.group(1).split()
        if m.group(2): pending_in = xs
        else: frames[-1][2].extend(xs)
        continue
    m2 = re.match(r'namespace\s+(\S+)', l)
    if m2:
        frames.append(('ns', m2.group(1), [])); continue
    if re.match(r'(noncomputable\s+)?section\b', l):
        frames.append(('sec', '', [])); continue
    if re.match(r'end\b', l) and len(frames) > 1:
        frames.pop(); continue

def resolutions(name, opens, cur):
    r = set()
    if name in consts: r.add(name)
    for o in opens:
        if o + '.' + name in consts and o + '.' + name not in prot: r.add(o + '.' + name)
    for c in cur:
        if c + '.' + name in consts: r.add(c + '.' + name)
    return r

# local-ish tokens: anything not resolvable as a constant -> treat as possible local var
alltoks = set()
for m in IDT.finditer(s): alltoks.add(m.group(2))
plain = set(t for t in alltoks if '.' not in t)

KW = set(l.rstrip('\n') for l in open(os.path.join(HERE, 'tokens.txt'), encoding='utf-8'))
# check new opens for conflicts with unqualified tokens per line
bad = collections.Counter()
for idx, l in enumerate(lines):
    opens, cur = active[idx]
    for m in IDT.finditer(l):
        t = m.group(2)
        if '.' in t or t in KW: continue
        for ns in nss:
            if ns in opens: continue
            full = ns + '.' + t
            if full in consts and full not in prot:
                if resolutions(t, opens, cur):
                    bad[ns] += 1
                    if bad[ns] < 3: print('conflict', ns, t, 'line', idx + 1)
allns = list(nss)
nss = [n for n in nss if not bad[n]]
saved = 0
res = []
for idx, l in enumerate(lines):
    if re.match(r'\s*(open|namespace|end|import)\b', l):
        res.append(l); continue
    opens, cur = active[idx]
    newopens = opens | set(nss)
    def rep(m):
        global saved
        at, t = m.group(1), m.group(2)
        for ns in allns:
            if ns not in newopens: continue
            if t.startswith(ns + '.'):
                rest = t[len(ns) + 1:]
                full = ns + '.' + rest
                if full not in consts or full in prot: return m.group(0)
                if rest.split('.')[0] in plain: return m.group(0)
                r = resolutions(rest, newopens, cur)
                if r == {full}:
                    saved += len(ns) + 1
                    return at + rest
        return m.group(0)
    res.append(IDT.sub(rep, l))
i = 0
while i < len(res) and res[i].startswith('import'): i += 1
if nss: res.insert(i, 'open ' + ' '.join(nss))
open(out, 'w', encoding='utf-8').write('\n'.join(res))
print('opened', nss, 'saved', saved, 'bytes', len('\n'.join(res).encode()))

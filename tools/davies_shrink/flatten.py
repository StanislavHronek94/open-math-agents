"""flatten.py in.lean out.lean blocked.json : put whole declarations on one line where safe."""
import re, sys, json, os
inp, out = sys.argv[1], sys.argv[2]
blocked = set(json.load(open(sys.argv[3]))) if len(sys.argv) > 3 and os.path.exists(sys.argv[3]) else set()
L = open(inp, encoding='utf-8').read().split('\n')
OPEN = '([{⟨⦃'; CLOSE = ')]}⟩⦄'
def ind(l): return len(l) - len(l.lstrip(' '))

class Fail(Exception): pass

def depth0_tokens(s):
    """yield (pos, token) for word tokens / symbols at bracket depth 0"""
    d = 0
    for m in re.finditer(r"[(\[{⟨⦃]|[)\]}⟩⦄]|[A-Za-z_][\w'.!?]*|=>|<;>|·|\|", s):
        t = m.group(0)
        if t in OPEN: d += 1
        elif t in CLOSE: d -= 1
        elif d == 0: yield m.start(), t

BAD_START = re.compile(r'(\||case\b|next\b|calc\b|conv\b|match\b|induction\b|cases\b|rcases\b.*\bwith\s*$|_\b|_=|_<|_≤|_>|_≥)')
ABSORB = {'suffices', 'try', 'first', 'all_goals', 'any_goals', 'repeat', 'iterate', 'focus', 'on_goal', 'classical', 'then', 'else', 'do', 'calc', 'conv', 'match', 'with', 'case', 'next', 'induction', 'cases'}

def ends_by(s):
    return re.search(r'(?:^|[\s:=(>])by$', s) is not None

def wrap_part(p, last):
    """make tactic part safe to be followed by ';'"""
    if last: return p
    toks = list(depth0_tokens(p))
    for pos, t in toks:
        if t == '|': raise Fail('bar')
    if p.startswith('·'):
        return '(' + p + ')'
    for pos, t in toks:
        if t in ABSORB:
            if t == 'with' and not re.search(r'\bwith\s*$', p): continue
            return '(' + p + ')'
        if t == 'by':
            return p[:pos] + '(' + p[pos:] + ')'
        if t == '=>':
            # fun x => ... is fine unless body contains by (handled above when found first)
            continue
    return p

def seq(parts):
    out = []
    i = 0
    while i < len(parts):
        p = parts[i]
        if p == 'classical':
            rest = seq(parts[i + 1:])
            out.append('classical ' + rest if rest else 'classical')
            return ';'.join(out)
        out.append(wrap_part(p, i == len(parts) - 1))
        i += 1
    return ';'.join(out)

def build(lines):
    # returns list of nodes (indent, content, kids)
    root = []; stack = []
    for l in lines:
        n = ind(l); node = [n, l.strip(), []]
        while stack and stack[-1][0] >= n: stack.pop()
        (stack[-1][2] if stack else root).append(node)
        stack.append(node)
    return root

FIELD = re.compile(r"^[A-Za-z_][\w']*(\s*\([^)]*\))*\s*:=")
def flat(node):
    n, c, kids = node
    if not kids: return c
    if any(FIELD.match(k[1]) for k in kids) or re.search(r'\bwhere$', c): raise Fail('field')
    if BAD_START.match(c) and kids: raise Fail('start')
    if re.search(r'(=>|\bthen|\belse|\bdo|\bcalc|\bwith)$', c): raise Fail('opener')
    cur = c
    if c.startswith('·'):
        body = c[1:].lstrip(' ')
        gap = len(c) - 1 - len(body)
        colc = n + 1 + gap
        if BAD_START.match(body) or re.match(r'(suffices|show)\b', body): raise Fail('bstart')
        cur = body; i = 0
        while i < len(kids) and kids[i][0] > colc and not ends_by(cur):
            cur = cur + ' ' + flat(kids[i]); i += 1
        if ends_by(cur) and i < len(kids) and kids[i][0] > colc:
            return '·' + flat([colc, cur, kids[i:]])
        rest = kids[i:]
        if any(k[0] != colc for k in rest): raise Fail('bind')
        parts = [cur] + [flat(k) for k in rest]
        for p in parts[1:]:
            if BAD_START.match(p): raise Fail('badpart')
        return '·' + seq(parts)
    if re.match(r'(suffices|show)\b', c): raise Fail('suff')
    i = 0
    prevlet = bool(re.match(r'(let|have)\b', c))
    while i < len(kids) and not ends_by(cur):
        k = kids[i]
        f = flat(k)
        cur = cur + (';' if i > 0 and re.match(r'(let|have)\b', kids[i-1][1]) else ' ') + f
        i += 1
    if i < len(kids):
        if not ends_by(cur): raise Fail('mode')
        tk = kids[i:]
        if len(set(k[0] for k in tk)) != 1: raise Fail('indent')
        parts = [flat(k) for k in tk]
        for p in parts:
            if BAD_START.match(p): raise Fail('badpart')
        cur = cur + ' ' + seq(parts)
    return cur

SUBOFF = os.environ.get('SUBOFF') == '1'
def balanced(x):
    b = 0
    for ch in x:
        if ch in OPEN: b += 1
        elif ch in CLOSE: b -= 1
        if b < 0: return False
    return b == 0
def emit(node, outl):
    n, c, kids = node
    if kids and (ends_by(c) or c.startswith("·")):
        try:
            f = flat(node)
            if balanced(f):
                outl.append(' ' * n + f); return
        except Fail:
            pass
    outl.append(' ' * n + c)
    tac = ends_by(c) and len(set(k[0] for k in kids)) == 1
    if not tac:
        for k in kids: emit(k, outl)
        return
    group = []
    def flush():
        if group:
            try:
                sq = seq([g[1] for g in group])
                if balanced(sq):
                    outl.append(' ' * group[0][0][0] + sq)
                else:
                    raise Fail('b')
            except Fail:
                for g in group: emit(g[0], outl)
            group.clear()
    for k in kids:
        f = None
        if not BAD_START.match(k[1]) and not k[1].startswith('·'):
            try:
                f = flat(k)
                if not balanced(f) or BAD_START.match(f) or f == 'classical': f = None
            except Fail:
                f = None
        if f is None:
            flush(); emit(k, outl)
        else:
            group.append((k, f))
    flush()

res = []; i = 0; nflat = 0; saved = 0; done = []; src = []
while i < len(L):
    l = L[i]
    if not l or l[0] == ' ' or l.startswith('import') or 'OMA.solution' in l:
        res.append(l); src.append(i); i += 1; continue
    j = i + 1
    while j < len(L) and L[j].startswith(' '): j += 1
    block = L[i:j]
    if j - i > 1 and i not in blocked and re.match(r'(@\[\w+\] ?)?(lemma|theorem|def|abbrev|instance)\b', l):
        try:
            nodes = build(block)
            if len(nodes) != 1: raise Fail('roots')
            s = flat(nodes[0])
            bal = 0
            for ch in s:
                if ch in OPEN: bal += 1
                elif ch in CLOSE: bal -= 1
                if bal < 0: raise Fail('bal')
            if bal != 0: raise Fail('bal')
            old = sum(len(x.encode()) + 1 for x in block)
            res.append(s); src.append(i); nflat += 1; saved += old - len(s.encode()) - 1; done.append(i)
            i = j; continue
        except Fail:
            pass
    if j - i > 1 and i not in blocked and not SUBOFF:
        nodes = build(block)
        outl = []
        for nd in nodes: emit(nd, outl)
        old = sum(len(x.encode()) + 1 for x in block)
        new = sum(len(x.encode()) + 1 for x in outl)
        if new < old:
            saved += old - new
        res.extend(outl); src.extend([i] * len(outl)); i = j; continue
    res.extend(block); src.extend([i] * len(block)); i = j
open(out, 'w', encoding='utf-8').write('\n'.join(res))
json.dump(done, open(out + '.done.json', 'w')); json.dump(src, open(out + '.src.json', 'w'))
print('flattened', nflat, 'saved', saved, 'bytes', len('\n'.join(res).encode()))

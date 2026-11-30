import re, sys, os, pickle, collections
sys.path.insert(0, os.path.dirname(__file__))
from lex import components, id_rest, id_start
from strip import strip_comments

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOKENS = [l.rstrip('\n') for l in open(os.path.join(HERE, 'tokens.txt'), encoding='utf-8') if l.strip()]
PAIRS = set()
for t in TOKENS + ['--', '/-', '-/']:
    for i in range(len(t) - 1):
        PAIRS.add(t[i:i + 2])

def is_word(c):
    return id_rest(c) or c == '.'

KEEP = set('·|$@%#?!\'.«»"')

CLOSE = set(')]}⟩⦄›')
INFIX = set(',:=+-*/^<>≤≥≠∈∉∧∨↔∘•×∣)]}⟩;∪∩⊆⊂⊇⊃≃≅▸ᶜ⁻→')
def can_join(a, b):
    if is_word(a) and is_word(b): return False
    if (is_word(a) or a in CLOSE) and b not in INFIX: return False
    if a in KEEP or b in KEEP: return False
    if a + b in PAIRS: return False
    return True

def squeeze_map(line):
    """returns squeezed line and list pos-> new pos for each original index"""
    out = []
    mp = [0] * (len(line) + 1)
    i = 0; n = len(line)
    while i < n:
        c = line[i]
        if c == ' ':
            j = i
            while j < n and line[j] == ' ': j += 1
            a = out[-1] if out else ''
            b = line[j] if j < n else ''
            for k in range(i, j): mp[k] = len(out)
            if a and b and not can_join(a, b):
                out.append(' ')
            i = j
            continue
        mp[i] = len(out)
        out.append(c); i += 1
    mp[n] = len(out)
    return ''.join(out), mp

def squeeze(line):
    return squeeze_map(line)[0]

ANCH = re.compile(r'(?:(?<![\w.])by|=>|·|<;>|(?<![\w.])then|(?<![\w.])else|(?<![\w.])do|(?<![\w.])from|(?<![\w.])calc|:=|\{) +')

def f_ind(n):
    return (n + 1) // 2

def final_col(n, c, p):
    """column of original content index p after transformation of line (n, c)"""
    cc = c
    if cc.startswith('· '):
        k = 2
        while k < len(cc) and cc[k] == ' ': k += 1
        cc2 = '·' + cc[k:]
        shift = k - 1
        if p < k: return None
        _, mp = squeeze_map(asciify(cc2)) if False else squeeze_map(cc2)
        return f_ind(n) + mp[p - shift]
    _, mp = squeeze_map(cc)
    return f_ind(n) + mp[p]

def split_anchors(lines):
    L = list(lines)
    res = []
    idx = 0
    while idx < len(L):
        n, c = L[idx]
        kids = []
        j = idx + 1
        while j < len(L) and L[j][0] > n:
            kids.append(L[j][0]); j += 1
        cut = None
        if kids:
            for m in ANCH.finditer(c):
                p = m.end()
                if p >= len(c): continue
                if m.start() == 0 and c.startswith('·'): continue
                a = n + p
                need = any(k >= a for k in kids)
                if not need:
                    fc = final_col(n, c, p)
                    if fc is None or any(f_ind(k) >= fc for k in kids):
                        need = True
                if need:
                    cut = p; break
        if cut is not None:
            L[idx] = (n, c[:cut].rstrip())
            L.insert(idx + 1, (n + cut, c[cut:]))
            res.append(L[idx]); idx += 1
            continue
        res.append((n, c)); idx += 1
    return res

def reindent(lines):
    out = []
    for n, c in lines:
        # bullets: '· ' -> '·' keeps anchor col n+2 -> n/2+1
        if c.startswith('· '):
            c = '·' + c[2:].lstrip(' ')
        out.append((f_ind(n), c))
    return out

ASCII = [('→', '->'), ('≤', '<='), ('≥', '>='), ('←', '<-'), ('↦', '=>')]

def asciify(c):
    for a, b in ASCII:
        c = c.replace(a, b)
    return c

def rename(text, D, protect):
    spans = list(components(text))
    cnt = collections.Counter()
    alltok = set()
    for a, b, q in spans:
        t = text[a:b]; alltok.add(t)
        if q: continue
        if t in D or t in protect: continue
        if re.fullmatch(r'(eq|proof|match)_\d+|eq_def|induct|elim|rec|mk', t): continue
        cnt[t] += 1
    # named-argument guards: tokens used as `(t :=` are kept
    for m in re.finditer(r'\(\s*([^\s():]+)\s*:=', text):
        cnt.pop(m.group(1), None)
    alpha = 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    rest = alpha + '0123456789'
    def gen():
        for x in alpha:
            yield x
        for x in alpha:
            for y in rest:
                yield x + y
        for x in alpha:
            for y in rest:
                for z in rest:
                    yield x + y + z
    g = gen()
    mapping = {}
    for t, k in sorted(cnt.items(), key=lambda x: -x[1] * len(x[0].encode())):
        while True:
            nm = next(g)
            if nm not in D and nm not in alltok:
                break
        if len(nm.encode()) >= len(t.encode()):
            continue
        mapping[t] = nm
    out = []; last = 0
    for a, b, q in spans:
        t = text[a:b]
        if t in mapping:
            out.append(text[last:a]); out.append(mapping[t]); last = b
    out.append(text[last:])
    return ''.join(out), mapping

def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('inp'); ap.add_argument('out')
    ap.add_argument('--no-squeeze', action='store_true')
    ap.add_argument('--no-indent', action='store_true')
    ap.add_argument('--no-ascii', action='store_true')
    ap.add_argument('--rename', action='store_true')
    ap.add_argument('--lemma', action='store_true')
    ap.add_argument('--join', action='store_true')
    a = ap.parse_args()
    s = strip_comments(open(a.inp, encoding='utf-8').read())
    raw = [l.rstrip() for l in s.split('\n')]
    imports = [l for l in raw if re.match(r'import\b', l)]
    body = [l for l in raw if l.strip() and not re.match(r'import\b', l)]
    lines = [(len(l) - len(l.lstrip(' ')), l.lstrip(' ')) for l in body]
    if not a.no_indent:
        lines = split_anchors(lines)
        lines = reindent(lines)
    if not a.no_ascii:
        lines = [(n, asciify(c)) for n, c in lines]
    if not a.no_squeeze:
        lines = [(n, squeeze(c)) for n, c in lines]
    if a.lemma:
        lines = [(n, re.sub(r'^((?:private )?)theorem ', r'\1lemma ', c)) for n, c in lines]
    if a.join:
        lines = join_lines(lines)
    text = '\n'.join(' ' * n + c for n, c in lines) + '\n'
    # keep the solution header readable for the lint regex
    if a.rename:
        D = pickle.load(open(os.path.join(HERE, 'dset.pkl'), 'rb'))
        protect = {'OMA', 'solution', 'type_of'}
        text, mp = rename(text, D, protect)
        with open(a.out + '.map', 'w', encoding='utf-8') as f:
            for k, v in mp.items(): f.write(f'{k} {v}\n')
    text = re.sub(r'(?:lemma|theorem) OMA\.solution\s*:\s*type_of%\s*@([\w.]+)\s*:=', r'theorem OMA.solution : type_of% @\1 :=', text)
    text = '\n'.join(imports) + '\n' + text
    open(a.out, 'w', encoding='utf-8').write(text)
    print('bytes', len(text.encode()))


BLOCKERS = re.compile(r'(?<![\w.])(by|then|else|do|from|calc|conv|fun|match|with)(?![\w.\'!?])|=>|·|<;>')

def depth0_blocker(c):
    d = 0; i = 0
    for m in re.finditer(r'[(\[{⟨⦃]|[)\]}⟩⦄]|' + BLOCKERS.pattern, c):
        t = m.group(0)
        if t in '([{⟨⦃': d += 1
        elif t in ')]}⟩⦄': d -= 1
        elif d <= 0: return True
    return False

def join_lines(lines):
    """lines: final (indent, content). join tactic siblings with ';'."""
    out = []
    # parent stack of (indent, content)
    stack = []
    for n, c in lines:
        while stack and stack[-1][0] >= n:
            stack.pop()
        parent = stack[-1][1] if stack else None
        prev = out[-1] if out else None
        ok = False
        if prev is not None and prev[0] == n and parent is not None and prev[2]:
            if (parent.endswith(' by') or parent.endswith(':=by') or parent == 'by' or parent.endswith('=>by') or parent.endswith('(by')) or parent.startswith('·'):
                if not depth0_blocker(prev[1]) and not re.match(r'(·|\||_|case\b|next\b|calc\b|<;>)', c) and not re.match(r'(case|next|·)', prev[1]):
                    ok = True
        if ok:
            out[-1] = (n, prev[1] + ';' + c, True)
        else:
            out.append((n, c, True))
        stack.append((n, c))
    return [(n, c) for n, c, _ in out]

if __name__ == '__main__':
    main()

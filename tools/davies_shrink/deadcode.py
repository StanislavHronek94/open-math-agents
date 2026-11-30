"""Remove top-level declarations whose full names are listed as unreached.
usage: deadcode.py in.lean unreached.txt out.lean [keep-names-file]
in.lean should be comment-stripped (no blank lines needed)."""
import re, sys
src, unr, out = sys.argv[1], sys.argv[2], sys.argv[3]
keep = set()
if len(sys.argv) > 4:
    keep = set(l.strip() for l in open(sys.argv[4], encoding='utf-8') if l.strip())
U = set()
for l in open(unr, encoding='utf-8'):
    if l.startswith('U '):
        n = l[2:].strip()
        n = re.sub(r'^_private\.[^ ]*?\.0\.', '', n)
        U.add(n)
lines = open(src, encoding='utf-8').read().split('\n')
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+([^\s:({\[]+)')
ns = []  # stack of ('ns', name) or ('sec', name)
cur_ns = lambda: '.'.join(x[1] for x in ns if x[0] == 'ns' and x[1])
removed = []
res = []
i = 0
n = len(lines)
def block_end(i):
    j = i + 1
    while j < n and (lines[j].startswith(' ') or lines[j].strip() == ''):
        j += 1
    return j
pending_prefix = []  # set_option ... in lines immediately before
while i < n:
    l = lines[i]
    m = re.match(r'^namespace\s+(\S+)', l)
    if m:
        for part in [m.group(1)]:
            ns.append(('ns', part))
        res.append(l); i += 1; continue
    m = re.match(r'^(noncomputable\s+)?section\b\s*(\S*)', l)
    if m:
        ns.append(('sec', m.group(2))); res.append(l); i += 1; continue
    m = re.match(r'^end\b\s*(\S*)', l)
    if m:
        if ns: ns.pop()
        res.append(l); i += 1; continue
    m = DECL.match(l)
    if m and m.group(1) != 'instance':
        name = m.group(2)
        full = name[len('_root_.'):] if name.startswith('_root_.') else (cur_ns() + '.' + name if cur_ns() else name)
        j = block_end(i)
        if full in U and full not in keep and name not in keep:
            # drop preceding 'set_option ... in' lines
            while res and (re.match(r'^(set_option|open|omit|include|variable)\b.*\bin\s*$', res[-1]) or re.match(r'^@\[[^\]]*\]\s*$', res[-1])):
                res.pop()
            removed.append((full, sum(len(x.encode()) + 1 for x in lines[i:j])))
            i = j; continue
        res.extend(lines[i:j]); i = j; continue
    res.append(l); i += 1
text = '\n'.join(res)
open(out, 'w', encoding='utf-8').write(text)
tot = sum(b for _, b in removed)
print('removed', len(removed), 'decls', tot, 'bytes')
with open(out + '.removed', 'w', encoding='utf-8') as f:
    for nm, b in removed: f.write(f'{b} {nm}\n')

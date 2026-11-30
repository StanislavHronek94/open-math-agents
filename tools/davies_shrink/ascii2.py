import re,sys,os
sys.path.insert(0,os.path.dirname(__file__))
from minify import PAIRS
inp,out=sys.argv[1],sys.argv[2]
s=open(inp,encoding='utf-8').read()
lines=s.split('\n')
res=[]
BINDER=re.compile(r'(∀|∃|∑|∏|⋃|⋂|∃!)\s*[^\s,]+\s*$')
def fix(l):
    if l.startswith('import') or 'OMA.solution' in l: return l
    l=re.sub(r'(?<![\w.\'])fun(?= )','λ',l)
    o=[];i=0
    while i<len(l):
        c=l[i]; prev=o[-1] if o else ''; nxt=l[i+1] if i+1<len(l) else ''
        if c in '≤≥' and nxt not in 'ᵐᶠ0' and prev not in 'ℝℕ' and not BINDER.search(''.join(o)):
            rep='<=' if c=='≤' else '>='
            if (prev+rep[0]) not in PAIRS and (rep[1]+nxt) not in PAIRS and not (prev and prev in '<>=-'):
                o.append(rep); i+=1; continue
        if c in '←→' and (c+nxt) not in PAIRS and (prev+c) not in PAIRS:
            rep='<-' if c=='←' else '->'
            if (prev+rep[0]) not in PAIRS and (rep[1]+nxt) not in PAIRS and not (prev and prev in '<>=-/'):
                o.append(rep); i+=1; continue
        o.append(c); i+=1
    return ''.join(o)
r='\n'.join(fix(l) for l in lines)
open(out,'w',encoding='utf-8').write(r); print(len(r.encode()))

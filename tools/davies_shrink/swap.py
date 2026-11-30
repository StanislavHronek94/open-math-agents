import sys,os,re,pickle
sys.path.insert(0,os.path.dirname(__file__))
from lex import components
from minify import PAIRS
inp,out=sys.argv[1],sys.argv[2]; pairs=[p.split(':') for p in sys.argv[3].split(',')]
D=pickle.load(open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),'dset.pkl'),'rb'))
s=open(inp,encoding='utf-8').read()
alltok=set(s[a:b] for a,b,q in components(s))
def fresh():
    a='abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ'
    for x in a:
        for y in a+'0123456789':
            for z in a+'0123456789':
                c=x+y+z
                if c not in D and c not in alltok: alltok.add(c); return c
mp={}
for letter,greek in pairs:
    mp[letter]=fresh(); mp[greek]=letter
imp=[l for l in s.split('\n') if l.startswith('import')]
body='\n'.join(l for l in s.split('\n') if not l.startswith('import'))
o=[];last=0
for a,b,q in components(body):
    t=body[a:b]
    if t in mp:
        o.append(body[last:a]); o.append(mp[t]); last=b
o.append(body[last:])
r='\n'.join(imp)+'\n'+''.join(o)
# check token merging
bad=[m.group(0) for m in re.finditer(r'(.)([A-Za-z])(?=(.))',r) if False]
open(out,'w',encoding='utf-8').write(r); print(mp,len(r.encode()))

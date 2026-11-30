import os,sys,pickle
sys.path.insert(0,os.path.dirname(__file__))
from lex import components
roots=['/opt/lean/lean-4.33.1-linux/src','/opt/lean/fc/.lake/packages','/opt/lean/fc/FormalConjectures','/opt/lean/fc/FormalConjecturesUtil','/opt/lean/fc/FormalConjecturesForMathlib']
W=set()
for r in roots:
    for dp,dn,fn in os.walk(r):
        for f in fn:
            if f.endswith('.lean'):
                s=open(os.path.join(dp,f),encoding='utf-8',errors='replace').read()
                for a,b,_ in components(s): W.add(s[a:b])
print(len(W))
pickle.dump(W,open(sys.argv[1],'wb'))

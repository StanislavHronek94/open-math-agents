import os,re,pickle
D=pickle.load(open('dset.pkl','rb'))
roots=['/opt/lean/lean-4.33.1-linux/src','/opt/lean/fc/.lake/packages','/opt/lean/fc/FormalConjectures','/opt/lean/fc/FormalConjecturesUtil','/opt/lean/fc/FormalConjecturesForMathlib']
S=set()
STR=re.compile(r'"((?:[^"\\\n]|\\.)*)"')
W=re.compile(r"[^\s\"(),\[\]{}.:;`]+")
for r in roots:
    for dp,dn,fn in os.walk(r):
        for f in fn:
            if f.endswith('.lean'):
                s=open(os.path.join(dp,f),encoding='utf-8',errors='replace').read()
                for m in STR.findall(s):
                    for w in W.findall(m): S.add(w)
                for m in re.findall(r'register_\w*option\s+([\w.]+)',s):
                    for c in m.split('.'): S.add(c)
print(len(S))
D|=S
pickle.dump(D,open('dset.pkl','wb')); print(len(D))

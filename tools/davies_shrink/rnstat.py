import sys,os,pickle,collections
sys.path.insert(0,os.path.dirname(__file__))
from lex import components
W=pickle.load(open('dset.pkl','rb'))
s=open(sys.argv[1],encoding='utf-8').read()
C=collections.Counter(); A=collections.Counter()
for a,b,q in components(s):
    t=s[a:b]; A[t]+=1
    if t not in W: C[t]+=1
tot=sum(len(t.encode())*c for t,c in C.items())
print('distinct nonmathlib',len(C),'bytes',tot)
print('save if each->3 bytes', sum((len(t.encode())-3)*c for t,c in C.items() if len(t.encode())>3))
allb=sum(len(t.encode())*c for t,c in A.items()); print('all ident bytes',allb)
for t,c in C.most_common(40): print(c,t)
print('---top by bytes')
for t,c in sorted(C.items(),key=lambda x:-len(x[0].encode())*x[1])[:40]: print(c*len(t.encode()),c,t)
print('---top mathlib by bytes')
for t,c in sorted(A.items(),key=lambda x:-len(x[0].encode())*x[1])[:60]: print(c*len(t.encode()),c,t)

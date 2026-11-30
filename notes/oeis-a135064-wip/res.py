from mpmath import mp, polyroots, mpf
from itertools import permutations
from sympy import symbols, Poly, real_roots, Integer
mp.dps=60
def fibs(N):
    f=[0,1]
    for i in range(N): f.append(f[-1]+f[-2])
    return f
F=fibs(300)
for (n,m) in [(1,1),(4,2),(11,5),(29,13)]:
    rts=polyroots([1,0,0,-10*n,0,-24*n],maxsteps=200,extraprec=200)
    vals=set()
    res=[]
    for p in permutations(range(5)):
        if p[0]!=0: continue
        th=sum(rts[p[i]]*rts[p[(i+1)%5]] for i in range(5))
        res.append(th)
    # evaluate candidate resolvents
    def R(t,sg): return t**6-6000*n*n*t**2-sg*36000*n*n*m*t-10000*n**4
    bad=0
    for th in res:
        if min(abs(R(th,1)),abs(R(th,-1)))>mpf(10)**(-20)*max(1,abs(th)**6): bad+=1
    print(n,m,"values",len(res),"not roots:",bad)
# integer roots search for Lucas n
t=symbols('t')
hits=[]
for k in range(0,60):
    n=F[2*k]+F[2*k+2]; m=F[2*k+1]
    for sg in (1,-1):
        P=Poly(t**6-6000*n*n*t**2-sg*36000*n*n*m*t-10000*n**4,t)
        for r in P.ground_roots():
            hits.append((k,n,sg,r))
print("rational roots:",hits)

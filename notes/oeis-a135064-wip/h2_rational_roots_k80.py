# independent: integer roots of t^6-6000n^2t^2-36000n^2mt-10000n^4 by exact real-root isolation + integer test
import sympy as sp
t=sp.symbols('t')
F=[0,1]
for i in range(300): F.append(F[-1]+F[-2])
hits=[]
for k in range(0,80):
    n=F[2*k]+F[2*k+2]; m=F[2*k+1]; assert n*n+4==5*m*m
    P=sp.Poly(t**6-6000*n**2*t**2-36000*n**2*m*t-10000*n**4,t)
    for r in sp.Poly(P).ground_roots():  # rational roots
        hits.append((k,n,r))
print(hits)

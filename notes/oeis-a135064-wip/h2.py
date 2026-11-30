from sympy import symbols, Poly, expand, real_roots, Rational, factor, sqrt, N, floor, ceiling, gcd
from math import isqrt, gcd as g
x,d,u,D=symbols('x d u D')
Q=5*d**4+100*x**4*d**2-162*x**2*d**2-1620*x**6+1125*x**4-81
H=expand(Q**2-144*x**4*d**2*(d**2+20*x**4))
print("H factor:",factor(H))
Hu=Poly(H.subs(d**2,u) if False else expand(H).subs({d:sqrt(u)}),u)
print("deg in u",Hu.degree())
# windows
for xv in [1,2,3,5,10,30,63,64,100,1000]:
    P=Poly(H.subs(x,xv),d)
    rr=[r for r in real_roots(P) if r>0]
    out=[]
    for r in rr:
        z=125*N(r,40)**2
        s1=z-(45*xv+3)**2; s2=z-(45*xv-3)**2
        out.append((float(N(r,12)),float(s1),float(s2)))
    print(xv,out)

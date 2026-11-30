from sympy import symbols, Poly, expand, Rational, factor, real_roots, N
from math import isqrt
x,u,e,t=symbols('x u e t')
Hu=25*u**4+(1000*x**4-1620*x**2)*u**3+(10000*x**8-48600*x**6+37350*x**4-810)*u**2+(-324000*x**10+747000*x**8-364500*x**6-16200*x**4+26244*x**2)*u+2624400*x**12-3645000*x**10+1265625*x**8+262440*x**6-182250*x**4+6561
def signs(expr,var=e):
    P=Poly(expand(expr),var)
    res=[]
    for k,c in enumerate(reversed(P.all_coeffs())):
        # shift x=64+t and look at coefficient signs in t
        cs=Poly(expand(c.subs(x,64+t)),t).all_coeffs()
        s=set(1 if v>0 else (-1 if v<0 else 0) for v in cs)
        res.append((k,sorted(s)))
    return res
U3=(( 45*x+3)**2+246)/Rational(125)
print("R3  u=U3+e :",signs(Hu.subs(u,U3+e)))
U1=((45*x-3)**2+241)/Rational(125)
print("R1  u=U1-e :",signs(Hu.subs(u,U1-e)))
U2a=((45*x-3)**2+246)/Rational(125); U2b=((45*x+3)**2+241)/Rational(125)
print("R2  u=U2a+e:",signs(Hu.subs(u,U2a+e)))
print("R2  u=U2b-e:",signs(Hu.subs(u,U2b-e)))
# other real roots in u for some x
for xv in (64,200):
    print(xv,[float(N(r)) for r in real_roots(Poly(Hu.subs(x,xv),u))])
# brute force x<=63 and beyond: integer d with H=0
hits=[]
Hd=lambda xv,dv: int(Hu.subs({x:xv,u:dv*dv}))
for xv in range(1,400):
    for dv in range(max(0,4*xv-3),5*xv+3):
        if Hd(xv,dv)==0: hits.append((xv,dv))
print("integer roots x<400:",hits)

from sympy import *
x,r=symbols('x r')
f=x**5-40*x**2-96
m=Poly(r**5-40*r**2-96,r)
# quotient g(x) = f(x)/(x-r) over Q(r)
g=x**4+r*x**3+r**2*x**2+(r**3-40)*x+(r**4-40*r)
al=AlgebraicNumber(CRootOf(m.as_expr(),0),alias='r')
F=factor_list(Poly(g.subs(r,al),x,extension=al))
print(F)

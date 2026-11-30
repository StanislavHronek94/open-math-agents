from sympy import *
x,r=symbols('x r')
a=-r**4/24+r**3/12-r**2/6+2*r-2; b=r**4/6+r**3/6-r**2/3-6*r-8
c=r**4/24-r**3/12+r**2/6-r+2; d=2*r+4
diff=expand(x**5-40*x**2-96-(x-r)*(x**2+a*x+b)*(x**2+c*x+d))
q,rem=div(Poly(diff,r,x),Poly(r**5-40*r**2-96,r,x))
print(rem); print(q.as_expr())

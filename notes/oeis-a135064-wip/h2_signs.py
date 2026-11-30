from sympy import symbols, Poly, expand, factor
x,u,e,t,W=symbols('x u e t W')
c3=1000*x**4-1620*x**2; c2=10000*x**8-48600*x**6+37350*x**4-810
c1=-324000*x**10+747000*x**8-364500*x**6-16200*x**4+26244*x**2
c0=2624400*x**12-3645000*x**10+1265625*x**8+262440*x**6-182250*x**4+6561
G=25*W**4+125*c3*W**3+125**2*c2*W**2+125**3*c1*W+125**4*c0
def show(name,expr):
    P=Poly(expand(expr.subs(x,64+t)),e) if expr.has(e) else Poly(expand(expr.subs(x,64+t))*1,e,t)
    print(name)
    for k,c in enumerate(reversed(P.all_coeffs())):
        cs=Poly(expand(c),t).all_coeffs()
        print("  e^%d: deg_t %d, signs %s"%(k,len(cs)-1,sorted(set((1 if v>0 else (-1 if v<0 else 0)) for v in cs))))
    return P
U1=(45*x-3)**2+241; U2a=(45*x-3)**2+246; U2b=(45*x+3)**2+241
P1=show("R1 W=U1-e",G.subs(W,U1-e))
P2=show("R2 W=U2a+e",G.subs(W,U2a+e))
print("width", expand(U2b-U2a))
show("G at U2b", G.subs(W,U2b)+0*e)
show("G at U2a", G.subs(W,U2a)+0*e)

from sympy import symbols, Poly, expand
x,e,t,W,s=symbols('x e t W s')
c3=1000*x**4-1620*x**2; c2=10000*x**8-48600*x**6+37350*x**4-810
c1=-324000*x**10+747000*x**8-364500*x**6-16200*x**4+26244*x**2
c0=2624400*x**12-3645000*x**10+1265625*x**8+262440*x**6-182250*x**4+6561
G=25*W**4+125*c3*W**3+125**2*c2*W**2+125**3*c1*W+125**4*c0
def sg(p,v):
    cs=Poly(expand(p),*v).coeffs(); return sorted(set((1 if c>0 else -1) for c in cs))
U1=(45*x-3)**2+241; U2a=(45*x-3)**2+246; U2b=(45*x+3)**2+241
P1=Poly(expand(G.subs(W,U1-e).subs(x,64+t)),e); A=[P1.coeff_monomial(e**k) for k in range(5)]
print("R1 disc 4*A2*A4-A3^2:", sg(4*A[2]*A[4]-A[3]**2,[t]))
print("G(U2b):", sg(G.subs(W,U2b).subs(x,64+t),[t]))
print("G(U2a):", sg(G.subs(W,U2a).subs(x,64+t),[t]))
for K in []:
  for off in [0,1]:
    print("bound W=%d(x+%d)^2+e, x=1+s:"%(K,off), sg(G.subs(W,K*(x+off)**2+e).subs(x,1+s),[s,e]))
U1t=expand(U1.subs(x,64+t))
print("A2-A3*U1:", sg(A[2]-A[3]*U1t,[t]))
print("A0,A1,A4:", sg(A[0],[t]), sg(A[1],[t]), A[4])

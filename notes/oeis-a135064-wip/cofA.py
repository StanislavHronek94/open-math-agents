import sys, itertools, time
from sympy import symbols, Poly, expand, QQ, Rational
from sympy.polys.matrices import DomainMatrix
a,b,c,d=symbols('a b c d')
e=-(a+b+c+d)
xs=[a,b,c,d,e]
def esym(k):
    return sum(__import__('functools').reduce(lambda p,q:p*q,[xs[i] for i in comb],1) for comb in itertools.combinations(range(5),k))
e2=Poly(expand(esym(2)),a,b,c,d); e3=Poly(expand(esym(3)),a,b,c,d); e4=Poly(expand(esym(4)),a,b,c,d); e5=Poly(expand(esym(5)),a,b,c,d)
th=Poly(expand(a*b+b*c+c*d+d*e+e*a),a,b,c,d)
dl=Poly(1,a,b,c,d)
for i in range(5):
    for j in range(i+1,5):
        dl=dl*Poly(xs[i]-xs[j],a,b,c,d)
t0=time.time()
base=th**6-25*e3*e5*th**2-e3**4
print("built",time.time()-t0, len(base.terms()), len((dl*th).terms()))
def monos(deg):
    return [m for m in itertools.product(range(deg+1),repeat=4) if sum(m)==deg]
M10=monos(10); M8=monos(8); M12=monos(12)
idx={m:i for i,m in enumerate(M12)}
# columns: A2 monomials * e2, A4 monomials * e4
cols=[]
e2t=e2.terms(); e4t=e4.terms()
for m in M10:
    col={}
    for (mm,cf) in e2t:
        k=tuple(x+y for x,y in zip(m,mm)); col[idx[k]]=col.get(idx[k],0)+cf
    cols.append(col)
for m in M8:
    col={}
    for (mm,cf) in e4t:
        k=tuple(x+y for x,y in zip(m,mm)); col[idx[k]]=col.get(idx[k],0)+cf
    cols.append(col)
import pickle
pickle.dump((M10,M8,M12,cols,{s:[(m,cf) for m,cf in (base - s*dl*th).terms()] for s in (1,-1)}),open('sys.pkl','wb'))
print("saved",time.time()-t0)

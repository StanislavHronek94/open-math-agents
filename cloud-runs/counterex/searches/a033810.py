# Exact target OMA.S_oeis_a033810.main: for n>=1, a n = ceil( sqrt(2 n ln2) + (3-2ln2)/6 + (9-4 ln2^2)/(72 sqrt(2 n ln2)) - 2 ln2^2/(135 n) )
# a n = least k with 1/2 <= 1 - prod_{i<k} (n-i)/n  i.e. prod <= 1/2
import mpmath, math, sys
from fractions import Fraction
mpmath.mp.dps=50
L2=mpmath.log(2)
N=int(sys.argv[1]); bad=0; close=[]
for n in range(1,N+1):
    # find a(n) via log sum in float, then confirm exactly around boundary with mpmath high precision
    s=0.0; k=0
    while True:
        # prod over i<k ; check prod<=1/2
        if s <= -math.log(2)+1e-9: break
        s+=math.log((n-k)/n) if n-k>0 else -1e300
        k+=1
    # refine with mpmath: compute exact-ish product for k-1,k,k+1
    def P(k):
        p=mpmath.mpf(1)
        for i in range(k): p*= mpmath.mpf(n-i)/n
        return p
    if n<=20000:
        while k>0 and P(k-1)<=mpmath.mpf(1)/2: k-=1
        while P(k)>mpmath.mpf(1)/2: k+=1
    t=mpmath.sqrt(2*n*L2)
    F=t+(3-2*L2)/6+(9-4*L2**2)/(72*t)-2*L2**2/(135*n)
    c=int(mpmath.ceil(F))
    frac=F-mpmath.floor(F)
    if frac<1e-3 or frac>1-1e-3: close.append((n,float(frac)))
    if c!=k:
        bad+=1
        if bad<=20: print("COUNTEREXAMPLE n=%d a(n)=%d formula=%s ceil=%d"%(n,k,mpmath.nstr(F,20),c),flush=True)
print("checked n=1..%d, mismatches=%d, near-integer formula values: %s"%(N,bad,close[:20]))

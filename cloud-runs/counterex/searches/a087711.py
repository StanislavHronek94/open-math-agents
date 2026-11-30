# Exact Lean target OMA.S_oeis_a087711.main:
# forall n m, 1<=n -> Composite(m-n) (truncated) -> (phi(m-n)+sigma(m+n)=2m \/ phi(m+n)+sigma(m-n)=2m \/ phi(m-n)+sigma(m+n)=phi(m+n)+sigma(m-n)) -> a n < m
# a n = sInf {k | (k-n).Prime and (k+n).Prime}  (truncated subtraction)
import sys
L=int(sys.argv[1]); NMAX=int(sys.argv[2])
M=2*L+10
phi=list(range(M+1)); sig=[0]*(M+1); isp=[True]*(M+1); isp[0]=isp[1]=False
for i in range(2,M+1):
    if isp[i]:
        for j in range(2*i,M+1,i): isp[j]=False
        for j in range(i,M+1,i): phi[j]-=phi[j]//i
for d in range(1,M+1):
    for j in range(d,M+1,d): sig[j]+=d
def a(n):
    k=0
    while True:
        if k-n>=0 and isp[max(k-n,0)] and isp[k+n]: return k
        if k-n<0 and False: pass
        k+=1
found=0
for n in range(1,NMAX+1):
    an=a(n)
    for m in range(n+4, an+1):  # need m <= a n to violate a n < m
        x=m-n
        if x>1 and not isp[x]:
            y=m+n
            e1=phi[x]+sig[y]==2*m; e2=phi[y]+sig[x]==2*m; e3=phi[x]+sig[y]==phi[y]+sig[x]
            if e1 or e2 or e3:
                print("COUNTEREXAMPLE n=%d m=%d a(n)=%d m-n=%d eqs=%s"%(n,m,an,x,(e1,e2,e3))); found+=1
print("checked n=1..%d, all m<=a(n); found %d"%(NMAX,found))

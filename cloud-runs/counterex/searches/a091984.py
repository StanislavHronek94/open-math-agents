# Exact target OMA.S_oeis_a091984.main: for all n>0 exists k, firstZero primeCounting (10^n) k and firstZero liStep (10^n) (k+1)
# liStep m = 0 if m<=1 else floor(li m), li = gamma + log log x + sum (log x)^(k+1)/((k+1)(k+1)!)  (= standard li(x) for x>1)
import subprocess, mpmath, sys
mpmath.mp.dps=60
def pi(x): return int(subprocess.check_output(['./lucy',str(x)]).split()[0])
def li_step(m):
    if m<=1: return 0
    v=mpmath.li(m)  # standard li(x) = gamma + ln ln x + sum ...
    f=int(mpmath.floor(v))
    assert abs(v-f)>1e-30 and abs(v-f-1)>1e-30
    return f
def orbit(f,x):
    o=[x]
    while x!=0: x=f(x); o.append(x)
    return o
for n in range(1,int(sys.argv[1])+1):
    op=orbit(pi,10**n); ol=orbit(li_step,10**n)
    kp=len(op)-1; kl=len(ol)-1
    print(n,"pi-steps",kp,"li-steps",kl,"OK" if kl==kp+1 else "COUNTEREXAMPLE", op, ol, flush=True)

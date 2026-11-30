import mpmath as mp
mp.mp.dps=20
f=lambda s: mp.zeta(s)*mp.zeta(1-s)-1
def wind(a,b,c,d,n=400):
    pts=[]
    for k in range(n): pts.append(mp.mpc(a+(b-a)*k/n,c))
    for k in range(n): pts.append(mp.mpc(b,c+(d-c)*k/n))
    for k in range(n): pts.append(mp.mpc(b-(b-a)*k/n,d))
    for k in range(n): pts.append(mp.mpc(a,d-(d-c)*k/n))
    pts.append(pts[0]); tot=0
    vals=[f(p) for p in pts]
    for u,v in zip(vals,vals[1:]): tot+=mp.arg(v/u)
    return float(tot/(2*mp.pi))
import sys
T0,T1=float(sys.argv[1]),float(sys.argv[2])
t=T0
while t<T1:
    w=wind(0.02,0.49,t,t+2)
    print(f"sigma in [0.02,0.49], t in [{t},{t+2}]: winding {w:.3f}",flush=True); t+=2

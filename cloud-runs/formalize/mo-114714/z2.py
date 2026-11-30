import mpmath as mp
mp.mp.dps=30
f=lambda s: mp.zeta(s)*mp.zeta(1-s)-1
best=None
for a in [0.05,0.1,0.15,0.2,0.25,0.3,0.35,0.4,0.45]:
  for b in [30.2,30.6,31.0,31.4,31.8]:
    v=abs(f(mp.mpc(a,b)))
    if best is None or v<best[0]: best=(v,a,b)
print(best)
r=mp.findroot(f,mp.mpc(best[1],best[2]))
print('root',r,'|f|',abs(f(r)),'zeta(s)',mp.zeta(r),'zeta(1-s)',mp.zeta(1-r))
print('check 1/zeta(1-s) - zeta(s):', mp.zeta(r)-1/mp.zeta(1-r))

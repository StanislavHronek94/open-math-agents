# Given S = V + Z = s (Z ~ N(0,1) independent of V with density g), V has conditional density
# proportional to g(v) phi(s - v); the event aV <= Z is V <= s/(1+a). The condition of the
# question says P(V < t | S=s) = P(V > t | S=s) with t = s/(1+a) (for V with a density).
# We print D(s) = P(V < t | s) - P(V > t | s) for several laws of V and a = 2.
import mpmath as mp
mp.mp.dps = 30
a = mp.mpf(2)
phi = lambda x: mp.exp(-x*x/2)
laws = {
 "N(0,1/a) [claimed iff]": lambda v: mp.exp(-a*v*v/2),
 "N(0,1)": lambda v: mp.exp(-v*v/2),
 "N(0.3,1/a)": lambda v: mp.exp(-a*(v-0.3)**2/2),
 "Laplace(1/sqrt(a))": lambda v: mp.exp(-abs(v)*mp.sqrt(2*a)),
 "Uniform[-1,1]": lambda v: 1 if abs(v) <= 1 else 0,
}
for name, g in laws.items():
    out = []
    for s in [-2, -0.5, 0.7, 1.5, 3]:
        t = mp.mpf(s)/(1+a)
        lo = mp.quad(lambda v: g(v)*phi(s-v), [-mp.inf, -1, t] if t > -1 else [-mp.inf, t])
        hi = mp.quad(lambda v: g(v)*phi(s-v), [t, 1, mp.inf] if t < 1 else [t, mp.inf])
        out.append(mp.nstr((lo-hi)/(lo+hi), 5))
    print(f"{name:24s} D(s) for s in [-2,-0.5,0.7,1.5,3]: {out}")

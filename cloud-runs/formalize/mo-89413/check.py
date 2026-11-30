# Numerical check: theta(q) = 1 + 2*sum_{n>=1} (-1)^n q^(n^2) is convex on [0,1).
# theta(q) = jtheta(4, 0, q) in mpmath. Second derivative via mpmath.diff on a grid; and
# second differences on a fine grid near q = 1.
import mpmath as mp
mp.mp.dps = 150
th = lambda q: mp.jtheta(4, 0, q)
direct = lambda q: 1 + 2*mp.nsum(lambda n: (-1)**n * q**(n*n), [1, mp.inf])
print("agreement jtheta vs series at q=0.3, 0.9:", th(0.3) - direct(0.3), th(mp.mpf('0.9')) - direct(mp.mpf('0.9')))
worst = None
N = 400
for k in range(1, N):
    q = mp.mpf(k) / N
    d2 = mp.diff(th, q, 2)
    if worst is None or d2 < worst[0]: worst = (d2, q)
print(f"grid q=k/{N}, k=1..{N-1}: min theta''(q) = {mp.nstr(worst[0], 8)} at q = {mp.nstr(worst[1], 6)}")
for q in ['0.99', '0.995', '0.998']:
    q = mp.mpf(q); print("theta''(", q, ") =", mp.nstr(mp.diff(th, q, 2), 8), " theta =", mp.nstr(th(q), 8))
print("theta''(0) =", mp.nstr(mp.diff(th, mp.mpf(0), 2), 8), "(series: theta = 1 - 2q + 2q^4 - ..., so theta''(0) = 0 and theta'' = 24 q^2 + O(q^7) near 0)")

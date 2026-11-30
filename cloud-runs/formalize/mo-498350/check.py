# Monte Carlo sanity check of E f(X) >= largest median of f(X), X ~ N(0, I_n), for a few convex f.
import numpy as np
rng = np.random.default_rng(0)
def largest_median(z):
    z = np.sort(z); n = len(z)
    # largest m with P(Z >= m) >= 1/2 (empirical): the value at index ceil(n/2)-1 from the top
    return z[n - (n + 1) // 2]
tests = {
  "n=1 |x|": (1, lambda x: np.abs(x[:, 0])),
  "n=1 exp(x)": (1, lambda x: np.exp(x[:, 0])),
  "n=1 max(x,1)": (1, lambda x: np.maximum(x[:, 0], 1.0)),
  "n=1 max(x,-0.3)": (1, lambda x: np.maximum(x[:, 0], -0.3)),
  "n=2 max(x1,x2)": (2, lambda x: np.max(x, axis=1)),
  "n=3 |x|^2": (3, lambda x: (x ** 2).sum(1)),
  "n=5 max_i x_i": (5, lambda x: np.max(x, axis=1)),
  "n=2 max(x1, 2*x2-1, 0.5)": (2, lambda x: np.maximum(np.maximum(x[:, 0], 2 * x[:, 1] - 1), 0.5)),
}
for name, (n, f) in tests.items():
    z = f(rng.standard_normal((2_000_000, n)))
    print(f"{name:28s} mean={z.mean():.4f} largest_median={largest_median(z):.4f} ok={z.mean() >= largest_median(z)}")

# Small-case check of J1 ∩ J2 = J1·J2 over QQ (sympy Groebner bases, elimination for the intersection).
import itertools, sys
from sympy import symbols, Matrix, groebner, QQ
def run(n, m, k):
    X = [[symbols(f'x{i}_{j}') for j in range(1, m+1)] for i in range(1, n+1)]
    gens = [X[i][j] for i in range(n) for j in range(m)]
    cols1 = [j for j in range(m) if j != k-1]
    J1 = [Matrix(n, n, lambda a, b: X[a][c[b]]).det() for c in itertools.combinations(cols1, n)]
    J2 = [Matrix(k, k, lambda a, b: X[r[a]][b]).det() for r in itertools.combinations(range(n), k)]
    t = symbols('t')
    G = groebner([t*f for f in J1] + [(1-t)*g for g in J2], t, *gens, order='lex', domain=QQ)
    inter = [g for g in G.exprs if not g.has(t)]
    prod = [f*g for f in J1 for g in J2]
    if not prod: prod = [0*gens[0]]
    GP = groebner(prod, *gens, order='grevlex', domain=QQ) if any(p != 0 for p in prod) else None
    GI = groebner(inter, *gens, order='grevlex', domain=QQ) if inter else None
    a = all(GP.contains(g) for g in inter) if GP else (len(inter) == 0)
    b = all(GI.contains(p) for p in prod if p != 0) if GI else all(p == 0 for p in prod)
    print(f"n={n} m={m} k={k}: #J1={len(J1)} #J2={len(J2)}  inter⊆prod={a}  prod⊆inter={b}", flush=True)
for (n, m, k) in [(1,1,1),(1,2,1),(2,2,1),(2,2,2),(2,3,1),(2,3,2),(2,4,1),(2,4,2)]:
    run(n, m, k)

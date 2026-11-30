# mo-89413: Convexity of Jacobi's theta function with zero argument

- Source: https://mathoverflow.net/questions/89413, Pascal Maillard, 2012-02-24, score 10, 0 answers (dump row: `source_row.txt`). License CC BY-SA 3.0 (before 2018-05-02).
- File: `mo-89413.lean`, sha256 `68ae11f4aa1fddcbffaf832e574669bd9bc51e26ef177822431b8809b035ebd6`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-89413); absent from `../pr_title_ids.json`.

## Verbatim source (the dump cuts the body at 1,200 chars; the cut falls inside the description of the asker's own proof, after the claim)

> Define Jacobi's theta function with argument zero and nome $q$ (often also denoted by one of the following: $\theta_0$, $\theta_4$, $\vartheta$, $\vartheta_4$ or $\vartheta_0$):
>
> $$\theta(q) = 1+2\sum_{n=1}^\infty (-1)^n q^{n^2}$$
>
> [plots]
>
> I am looking for a simple/standard/illuminating proof of the fact that $\theta(q)$ is convex for $q\in[0,1]$. The proof I found goes like this: [...] (cut)

## Pre-checks

- Definite claim: *the fact that $\theta(q)$ is convex for $q\in[0,1]$*. The request for a simple proof is not a statement; the file states the fact (said in the docstring).
- Printed slip: `check.py` (mpmath, 150 digits; θ = `jtheta(4, 0, q)`, checked against the defining series at q = 0.3, 0.9 to 1e-151) evaluates θ'' on the grid q = k/400, k = 1..399; min θ'' = 4.6e-169 > 0 (`check.out.txt`). Values beyond q ≈ 0.993 are below the working precision (θ itself is ~1e-106 at q = 0.99), so the two negative readings printed there (|θ''| ~ 1e-168, at 0.995 and 0.998) are rounding noise, not evidence; θ''(0.99) = 5.1e-97 > 0. Near 0, θ = 1 − 2q + 2q⁴ − …, so θ'' = 24q² + O(q⁷) ≥ 0. No slip found.
- Trivial: no; the asker's own proof needs two regimes (term-pairing near 0, the Gaussian/Jacobi-transformed series near 1). Not a consequence of the definition plus one identity.
- Degenerate: q = 1 is outside the domain of convergence ((-1)^n does not tend to 0); in Lean the `tsum` of a non-summable family is 0, which would give θ(1) = 1 instead of the limit 0. Hence the domain `Set.Ico 0 1` (see conventions); convexity on [0,1) of a function that extends continuously to [0,1] is the same as convexity of the extension on [0,1].

## Conventions (each also in the module docstring)

1. θ(q) = `1 + 2 * ∑' n : ℕ, (-1)^(n+1) * q^((n+1)^2)` (source sum from n = 1, re-indexed).
2. Domain `Set.Ico (0:ℝ) 1` instead of [0,1], for the reason above.
3. Convex = `ConvexOn ℝ`.

## Findings

None beyond the numerical check.

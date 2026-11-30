# mo-498350: Proof of skew inequality for convex functions of Gaussian measure?

- Source: https://mathoverflow.net/questions/498350, Drew Brady, 2025-07-28, score 4, 1 answer (dump row: `source_row.txt`). License CC BY-SA 4.0.
- File: `mo-498350.lean`, sha256 `648dac605749b40d403312f9f68928dd6dde3619c9b45b4d4ab7ebb4f7203a5e`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream file: first try 429 rate limit, retry 404; no PR title containing mo-498350); also absent from `../pr_title_ids.json`.

## Verbatim source (whole body; 343 chars, not cut)

> Let $X$ be a standard $n$-dimensional Gaussian random variable, and $f \colon \mathbb{R}^n \to \mathbb{R}$.
>
> It is known (see Remark 2.4.2 in this paper) that if $f$ is convex, then
> $$
> \mathbb{E} f(X) \geq \mathrm{med}(f(X)).
> $$
> Above, $\mathrm{med}(Z)$ denotes the (largest) median of $Z$.
>
> Is there a simple/direct proof of this inequality?

## Pre-checks

- Definite claim: *if $f$ is convex, then $\mathbb{E} f(X) \geq \mathrm{med}(f(X))$*, with med = largest median. The question asks for a simple proof of this known fact; per the task rules the file states the fact itself and says so in the docstring.
- Printed slip: `check.py` (Monte Carlo, 2·10⁶ samples, seed 0) tests 8 convex functions in n = 1, 2, 3, 5, including the kinked `max(x, c)` cases where the largest median sits at the kink; all satisfy mean ≥ largest empirical median (`check.out.txt`). No slip found.
- Trivial: no. It does not follow from the definitions plus one textbook identity (Jensen gives E f(X) ≥ f(E X) = f(0), which is not the median of f(X)).
- Degenerate objects: (a) non-integrable convex f, e.g. f(x) = exp(|x|²): E f(X) = +∞ and the inequality holds, but Lean's `∫` of a non-integrable function is 0, which would break the literal statement; hence the hypothesis `Integrable f μ`, which loses nothing (the excluded case is the trivially true +∞ case). (b) n = 0: μ is a point mass, f is a constant c, every median m has m ≤ c = E f(X); fine.

## Conventions (each also in the module docstring)

1. ℝⁿ = `Fin n → ℝ`, all `n : ℕ` (n = 0 included, harmless). Convexity is norm-independent, and the Gaussian law is defined coordinatewise, so the sup norm of this type plays no role.
2. Standard n-dimensional Gaussian law: `Measure.pi (fun _ => gaussianReal 0 1)` (i.i.d. N(0,1) coordinates = N(0, I_n)). `𝔼 f(X)` = `∫ x, f x ∂μ` (the law of X replaces the random variable; the statement only involves the distribution of f(X)).
3. Convex = `ConvexOn ℝ Set.univ f`.
4. Integrability hypothesis, see degenerate check (a).
5. Median: m is a median of Z if P(Z ≥ m) ≥ 1/2 and P(Z ≤ m) ≥ 1/2 (`ENNReal` measures of `{x | m ≤ f x}` and `{x | f x ≤ m}`). "E Z ≥ largest median" ⇔ "E Z ≥ every median": the set of medians is a closed bounded interval, so the largest one exists, is a median, and dominates all others.

## Findings

HYPOTHESIS: none beyond the Monte Carlo sanity check above.

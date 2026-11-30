# mo-418204: P[aV ≤ Z | V+Z] = P[aV ≥ Z | V+Z] a.s. iff V = Z'/√a

- Source: https://mathoverflow.net/questions/418204, Boby, 2022-03-15, score 4, 0 answers (dump row: `source_row.txt`). License CC BY-SA 4.0.
- File: `mo-418204.lean`, sha256 `c5b971ba870f2883c03f852adb6506f76683cb5adbf1c7377a7521c83cd1ad9f`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-418204); absent from `../pr_title_ids.json`.

## Verbatim source (body cut by the dump at 1,200 chars, after the claim and the proof of the easy direction)

> Consider a pair of independent random variables $(V,Z)$ where $Z$ is standard normal. Now suppose that the following equality holds: for a given $a>0$
> \begin{align}
> \mathbb{P}[ a V\le Z| V+Z]=\mathbb{P}[aV \ge Z| V+Z] \text{ a.s.}
> \end{align}
>
> Question: Can we show that the above is true if and only if $V=\frac{1}{\sqrt{a}}Z'$ where $Z'$ is standard normal independent of $Z$?
>
> To show the forward direction note that if we choose $V=\frac{1}{\sqrt{a}}Z'$, we get [...] which is true by summary.
>
> The other direction appears to be hard or not true. I am not sure.
>
> I was thinking of re-writing the equality … (cut)

## Pre-checks

- Definite claim: *Can we show that the above is true if and only if $V=\frac{1}{\sqrt{a}}Z'$ where $Z'$ is standard normal independent of $Z$?* (yes/no question about a definite equivalence). Stated as the equivalence; the author doubts the *only if* half, so a disproof is a live possibility.
- Printed slip: `check.py` (mpmath quadrature, a = 2) computes D(s) = P(V < t | S = s) − P(V > t | S = s), t = s/(1+a), which is the condition for V with a density. For V ~ N(0, 1/a), D = 0 at s = −2, −0.5, 0.7, 1.5, 3 (the claimed case works); for N(0,1), N(0.3, 1/a), Laplace and Uniform[−1,1], D ≠ 0 (`check.out.txt`). No slip; this does not decide the *only if* direction in general.
- Trivial: no (the *only if* direction is a characterisation problem; the author could not do it).
- Degenerate objects: a = 0 is excluded by the source (a > 0), kept as a hypothesis. A degenerate V (constant) is allowed by the source and is a legitimate test case of the *only if* direction (it fails the condition unless ... it never satisfies it for all s, so it is no counterexample). Atoms of V are allowed; the statement uses the source's two events `aV ≤ Z` and `aV ≥ Z` literally, ties included.

## Conventions (each also in the module docstring)

1. Probability space `(Ω, P)` with `Ω : Type`, `IsProbabilityMeasure P`; V, Z measurable real functions; independence = `IndepFun V Z P`; *Z standard normal* = `P.map Z = gaussianReal 0 1`.
2. `P[A | V+Z]` = `condExp (MeasurableSpace.comap (V+Z) _) P (A.indicator 1)`; *a.s.* = `=ᵐ[P]`. The event `aV ≥ Z` is written `Z ≤ a·V`.
3. *V = Z'/√a with Z' standard normal independent of Z*: given that V is independent of Z (a standing hypothesis), this holds for some such Z' (on an extension of the space) iff the law of V is N(0, 1/a); stated as `P.map V = gaussianReal 0 a⁻¹`. Equality in law is the only reading available for a statement about the conditional probabilities, which depend only on the joint law of (V, Z).
4. `a : ℝ≥0` with `0 < a` (so `a⁻¹` is the variance in `ℝ≥0`, as `gaussianReal` takes).

## Findings

HYPOTHESIS (heuristic, not checked rigorously): for V with a density g, writing m(v) = g(v)e^{v²/2}·e^{-(1+a)v²/2}·…, the condition reduces to a convolution identity whose only positive solutions appear to be the N(0, 1/a) density, which would support the *only if* direction for absolutely continuous V. Not used anywhere in the statement.

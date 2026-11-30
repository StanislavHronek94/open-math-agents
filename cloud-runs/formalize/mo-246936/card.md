# mo-246936: Generalizing the fundamental theorem of projective geometry

- Source: https://mathoverflow.net/questions/246936, alvarezpaiva, 2016-08-06, score 7, 0 answer(s) (dump row: `source_row.txt`). License CC BY-SA 3.0 (per the dump's meta, post before 2018-05-02).
- File: `mo-246936.lean`, sha256 `ece41bf3b66c7e95e619d731a0b3e59e24b19a5e062a03358fa500c2c9267bd4`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-246936); absent from the PR-title set as refreshed at 11:24 UTC.

## Verbatim source (whole body, 562 chars, not cut)

> A basic theorem of projective geometry states that any bijection that sends real projective $n$-space to itself and takes projective lines to projective lines is a projective transformation (it is induced from an invertible linear map from $\mathbb{R}^{n+1}$ to itself). 
> 
> Question. Is a bijection (or a homeomorphism) from an open convex subset of $\mathbb{R}^n$ to itself that sends line segments to line segments the restriction of a projective transformation?
> 
> I think this is true (and must be known) if the open convex subset is the ball (or an ellipsoid).

## Pre-checks

- Definite claim: *Is a bijection (or a homeomorphism) from an open convex subset of $\mathbb{R}^n$ to itself that sends line segments to line segments the restriction of a projective transformation?* (yes/no). Stated as the affirmative answer for bijections, the stronger version (it implies the homeomorphism version).
- Printed slip: no computable data; not applicable.
- Trivial: no for n ≥ 2.
- Degenerate objects: n = 1 (and n = 0): every increasing bijection of an open interval sends segments to segments, and most are not fractional linear, so the literal all-n claim is false for a trivial reason. The source's context is the fundamental theorem of projective geometry, which needs dimension ≥ 2; the statement assumes `2 ≤ n` and says so in the docstring. U = ∅ is allowed and harmless.

## Conventions (each also in the module docstring)

1. ℝⁿ = `EuclideanSpace ℝ (Fin n)`, `2 ≤ n`.
2. U open and convex; `Set.BijOn f U U` for a total function f (values off U irrelevant).
3. Sends segments to segments: ∀ x y ∈ U, ∃ a b, `f '' segment ℝ x y = segment ℝ a b`. The source does not say that endpoints go to endpoints, so this is not assumed.
4. Projective transformation: x ↦ (⟪c,x⟫ + d)⁻¹ • (A x + b), with the denominator non-zero on U. The (n+1)×(n+1) matrix is not required to be invertible; that follows because the image U is open and non-degenerate (when U is non-empty).

## Findings

None.

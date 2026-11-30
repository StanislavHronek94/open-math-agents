# mo-485305: Questions about dense injective curves in the plane

- Source: https://mathoverflow.net/questions/485305, Daniel Asimov, 2025-01-03, score 3, 0 answers (dump row: `source_row.txt`). License CC BY-SA 4.0.
- File: `mo-485305.lean`, sha256 `c009a26a2c86af8eeb4bc6b6ba0aed63bb9385aea2bc032394c73d584fa2f4af`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-485305); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 714 chars, not cut; the dump renders the set of r as "{0, 1, ..., ∞, }")

> Fix a choice of r ∈ {0, 1, ..., ∞, } and consider Cr functions f : ℝ → ℝ2 that are both injective and dense.
>
> Since these are all continuous, one-to-one, and dense, call such functions "COD" functions.
>
> Suppose f, g : ℝ → ℝ2 are each COD.
>
> Questions:
>
> • Are the image complements, im(f)c = ℝ2 - f(ℝ) and im(g)c = ℝ2 - g(ℝ), necessarily homeomorphic?
>
> • If so, does there always exist a homeomorphism h : ℝ2 → ℝ2 taking im(f) onto im(g) ?
>
> • Is there always a continuous family of COD functions between f and g ?
>
> (I.e., a continuous F : ℝ × [0, 1] → ℝ2 such that ft := F | ℝ × {t} : ℝ → ℝ2 is COD for all t ∈ [0, 1], with f0 = f and f1 = g .)
>
> The answers may of course depend on the degree r of differentiability.

## Pre-checks

- Definite claim: *Are the image complements, im(f)c = ℝ2 - f(ℝ) and im(g)c = ℝ2 - g(ℝ), necessarily homeomorphic?* (yes/no, for a fixed r). Stated for r = 0 as the affirmative answer. Questions 2 and 3 are separate (question 2 is asked only "if so") and are not stated.
- Printed slip: no computable data; not applicable.
- Trivial: no.
- Degenerate objects: if no COD function existed the statement would be vacuous. The source presupposes they exist. HYPOTHESIS (sketch, not checked formally): they do exist for r = 0. Enumerate a countable dense set and extend an arc step by step to pass near each point while avoiding the arc built so far. The complement of an arc in the plane is open and connected, so each extension is possible. Domain ℝ is non-empty; no other degenerate case.

## Conventions (each also in the module docstring)

1. ℝ² = `EuclideanSpace ℝ (Fin 2)`; *dense* = `DenseRange f`; *injective* = `Function.Injective f`.
2. r = 0, C⁰ = `Continuous`. Why this r: the source fixes an unspecified r and warns the answer may depend on it. r = 0 is the strongest case (C^r ⊆ C⁰ for every r), so stating ∀ r would be logically the same as stating r = 0. This file therefore states r = 0 explicitly; r ≥ 1 would be separate statements.
3. *Homeomorphic* = `Nonempty ((Set.range f)ᶜ ≃ₜ (Set.range g)ᶜ)` with subspace topologies.

## Findings

None beyond the existence sketch above.

# mo-271482: Hausdorff dimension and sigma finiteness

- Source: https://mathoverflow.net/questions/271482, Longyearbyen, 2017-06-05, score 7, 1 answer (dump row: `source_row.txt`). License: CC BY-SA 3.0 (post before 2018-05-02, per the dump's meta).
- File: `mo-271482.lean`, sha256 `703ce71a7c9c0c51633aae8ffd5a7167e643f156b6df20dad28cb0e2f3bbf6a1`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream file 404; no PR title containing mo-271482) and the full PR-title harvest of 30 Nov ~10:30 UTC (`../pr_title_ids.json`, id absent).

## Verbatim source (whole body; 269 chars, not cut)

> If a function $ f : \mathbf{R} \to \mathbf{R} $ is $\mathscr{C}^{0,\alpha}$ for every $ 0 < \alpha < 1 $ then its graph has Hausdorff dimension $1$.
>
> I would like to see an example of such a function with a NON $\sigma$ finite graph (with respect to $\mathscr{H}^{1}$).

## Pre-checks

- Definite claim: *I would like to see an example of such a function with a NON σ finite graph (with respect to ℋ¹)*, i.e. the existence of f : ℝ → ℝ, C^{0,α} for every 0 < α < 1, whose graph is not σ-finite for ℋ¹. Stated as an existence theorem (the affirmative answer); a disproof of `main` would show no such f exists.
- Printed slip: no finite/indexed data in the source to compute; not applicable.
- Trivial: no. It is not a consequence of the definitions; it needs a construction (the first sentence of the source, dim = 1, is the easy part and is not the claim).
- Degenerate object: the statement is existential, so a degenerate object can only make it easier if it satisfies both conditions; constant and Lipschitz f have graphs of locally finite ℋ¹ measure, so they do not. Nothing to exclude.

## Conventions (each also in the module docstring)

1. `C^{0,α}` = global α-Hölder: `∃ C : ℝ≥0, HolderWith C α f`, for each `α : ℝ≥0` with `0 < α < 1`. Why: the source does not say global or local. For an existence claim the global reading is the stronger one, and it loses nothing: an example that is α-Hölder on `[0,1]` for all α < 1 extends by constants to a globally α-Hölder function on ℝ whose graph contains the old graph (so is still not σ-finite).
2. The plane is `EuclideanSpace ℝ (Fin 2)` (Euclidean metric), not `ℝ × ℝ` (Mathlib's sup metric). Hausdorff measure depends on the metric; the source means the Euclidean plane. (σ-finiteness is the same for both metrics, since they are bi-Lipschitz equivalent, but the Euclidean one is the literal reading.)
3. Graph = `{p | p 1 = f (p 0)}`, i.e. the points (x, f x).
4. ℋ¹ = `MeasureTheory.Measure.hausdorffMeasure 1` (Mathlib's `μH[1]`).
5. "σ-finite graph" = covered by countably many sets `S n` with `ℋ¹ (S n) < ⊤`. The sets are arbitrary (not required measurable or inside the graph); for an outer measure this is equivalent to the version with measurable subsets of the graph, since `μH` is outer regular via measurable hulls (`toMeasurable`).

## Findings

None (no computation applies).

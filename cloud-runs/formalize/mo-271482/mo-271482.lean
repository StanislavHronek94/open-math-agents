import Mathlib

/-!
# Hausdorff dimension and sigma finiteness

Source: https://mathoverflow.net/questions/271482
Credit: ＠StanislavHronek94
Problem by Longyearbyen (MathOverflow; CC BY-SA 3.0).

The question: *If a function f : ℝ → ℝ is C^{0,α} for every 0 < α < 1 then its graph has
Hausdorff dimension 1. I would like to see an example of such a function with a NON σ finite
graph (with respect to ℋ¹).* This file states that such an example exists.

Conventions: `C^{0,α}` is read as global α-Hölder continuity, `HolderWith C α f` for some
constant `C` (the exponent `α` and the constant are in `ℝ≥0`); for a single example this is no
loss, since a function that is α-Hölder on `[0, 1]` for every `α < 1` extends to a globally
α-Hölder function on `ℝ` (constant outside `[0, 1]`) with the same graph over `[0, 1]`. The graph
`{(x, f x)}` lives in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` with its Euclidean metric,
and `ℋ¹` is Mathlib's one-dimensional Hausdorff measure `μH[1]` there. *σ-finite* means: the graph
is covered by countably many sets of finite `ℋ¹` measure; the statement asks for a graph that is
not covered by any such sequence.
-/

namespace OMA.S_mo_271482

theorem main : ∃ f : ℝ → ℝ,
    (∀ α : NNReal, 0 < α → α < 1 → ∃ C : NNReal, HolderWith C α f) ∧
    ¬ ∃ S : ℕ → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ n, MeasureTheory.Measure.hausdorffMeasure 1 (S n) < ⊤) ∧
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = f (p 0)} ⊆ ⋃ n, S n := by
  sorry

end OMA.S_mo_271482

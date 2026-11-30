import Mathlib

/-!
# Continuous homomorphism from the real numbers to the group of diffeomorphisms

Source: https://mathoverflow.net/questions/512153
Credit: ＠StanislavHronek94
Problem by Mauro Patrão (MathOverflow; CC BY-SA 4.0).

The question: *It is a well known fact that every continuous homomorphism from the real numbers ℝ
to a Lie group G is given by the flow of a smooth vector field. Is every continuous homomorphism
from ℝ to the group of diffeomorphisms of a compact smooth manifold M with the compact open
topology given by the flow of a smooth vector field?* This file states the affirmative answer.

Conventions: a compact smooth manifold is a compact Hausdorff space `M` with a `C^∞` atlas
modelled on `EuclideanSpace ℝ (Fin n)` for some `n : ℕ` (the trivial model with corners `modelWithCornersSelf`, so
without boundary; `M : Type`); smooth is `C^∞`, written `((⊤ : ℕ∞) : WithTop ℕ∞)`. A homomorphism from `ℝ` to the diffeomorphism group is a family
`φ : ℝ → M → M` with `φ 0 = id`, `φ (s + t) = φ s ∘ φ t` and every `φ t` smooth (each `φ t` is
then a diffeomorphism with inverse `φ (-t)`). Since `M` is compact Hausdorff, continuity of
`t ↦ φ t` for the compact-open topology is the same as joint continuity of `(t, x) ↦ φ t x`,
which is what is assumed. *Given by the flow of a smooth vector field* is stated as: the map
`(t, x) ↦ φ t x` is smooth on `ℝ × M`. This is equivalent: the flow of a smooth vector field on
a compact manifold is jointly smooth, and a jointly smooth one-parameter group is the flow of
its smooth velocity field `x ↦ d/dt φ t x` at `t = 0`.
-/

namespace OMA.S_mo_512153

theorem main : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (φ : ℝ → M → M),
    φ 0 = id → (∀ s t, φ (s + t) = φ s ∘ φ t) →
    (∀ t, ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ((⊤ : ℕ∞) : WithTop ℕ∞) (φ t)) →
    Continuous (fun q : ℝ × M => φ q.1 q.2) →
    ContMDiff ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × M => φ q.1 q.2) := by
  sorry

end OMA.S_mo_512153

import Mathlib

/-!
# Neighborly family of coins

Source: https://mathoverflow.net/questions/198847
Credit: ＠StanislavHronek94
Problem by Hao Chen (MathOverflow; CC BY-SA 3.0).

The question: *Find 5 identical coins. Can you arrange them so that every coin is touching every
other coin? The solution is here. The hint is: use the third dimension. ... Can you prove that six
coins can not be arranged to pairwisely touch each other? ... Here, "coins" in higher dimensions
refer to 2-dimensional unit disks ..., but the relative interiors of the disks / balls are
disjoint.* This file states the claim of the first bullet: six coins cannot be arranged in
3-space so that every two of them touch.

Conventions: 3-space is `EuclideanSpace ℝ (Fin 3)`. A coin is a closed unit disk
`{c + a • u + b • v | a² + b² ≤ 1}` with centre `c` and an orthonormal pair `u, v` spanning its
plane; its relative interior is the same set with `a² + b² < 1`. *Touching* means that the two
closed disks meet, and the arrangement must keep the relative interiors of any two coins
disjoint (as the source requires). The six coins are indexed by `Fin 6`.
-/

namespace OMA.S_mo_198847

theorem main : ¬ ∃ (c u v : Fin 6 → EuclideanSpace ℝ (Fin 3)),
    (∀ i, ‖u i‖ = 1 ∧ ‖v i‖ = 1 ∧ inner ℝ (u i) (v i) = 0) ∧
    ∀ i j, i ≠ j →
      (∃ a b a' b' : ℝ, a ^ 2 + b ^ 2 ≤ 1 ∧ a' ^ 2 + b' ^ 2 ≤ 1 ∧
        c i + a • u i + b • v i = c j + a' • u j + b' • v j) ∧
      ¬ (∃ a b a' b' : ℝ, a ^ 2 + b ^ 2 < 1 ∧ a' ^ 2 + b' ^ 2 < 1 ∧
        c i + a • u i + b • v i = c j + a' • u j + b' • v j) := by
  sorry

end OMA.S_mo_198847

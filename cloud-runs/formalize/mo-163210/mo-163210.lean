import Mathlib

/-!
# Products of spaces containing no copies of ℓ₂(Γ)

Source: https://mathoverflow.net/questions/163210
Credit: ＠StanislavHronek94
Problem by M.González (MathOverflow; CC BY-SA 3.0).

The question: *Given an infinite set Γ, I would like to know if the class of Banach spaces
containing no copies of ℓ₂(Γ) is stable under finite products. When Γ is countable the answer is
positive.* This file states the affirmative answer, in the equivalent form for a product of two
spaces: if `X × Y` contains a copy of `ℓ₂(Γ)`, then `X` or `Y` does.

Conventions: Banach spaces are real (`NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`), with
`X Y : Type`; `Γ : Type` is infinite and `ℓ₂(Γ)` is `lp (fun _ : Γ => ℝ) 2`. A space `Z`
*contains a copy of ℓ₂(Γ)* if there is an isomorphic embedding, i.e. a continuous linear map
`T : ℓ₂(Γ) →L[ℝ] Z` that is bounded below (`c * ‖x‖ ≤ ‖T x‖` for some `c > 0`); its range is then
a closed subspace isomorphic to `ℓ₂(Γ)`. The product `X × Y` carries Mathlib's sup norm; any
other product norm is equivalent, and the property is invariant under isomorphism. Stability
under finite products follows from the case of two factors by induction (the empty product is
`0`, which contains no copy of the infinite-dimensional `ℓ₂(Γ)`).
-/

namespace OMA.S_mo_163210

theorem main : ∀ (Γ X Y : Type) [Infinite Γ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    (∃ (T : lp (fun _ : Γ => ℝ) 2 →L[ℝ] X × Y) (c : ℝ), 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x‖) →
    (∃ (T : lp (fun _ : Γ => ℝ) 2 →L[ℝ] X) (c : ℝ), 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x‖) ∨
    (∃ (T : lp (fun _ : Γ => ℝ) 2 →L[ℝ] Y) (c : ℝ), 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x‖) := by
  sorry

end OMA.S_mo_163210

import Mathlib

namespace OMA.A135064

theorem d5_dec : ∀ h : Equiv.Perm (Fin 5), Equiv.Perm.sign h = 1 →
    (∀ j : Fin 5, ((finRotate 5) ^ (j : ℕ) * h) ^ 3 = 1 → (finRotate 5) ^ (j : ℕ) * h = 1) →
    (∀ i, h i = h 0 + i) ∨ (∀ i, h i = h 0 - i) := by
  decide +kernel

theorem conj_dec : ∀ c : Equiv.Perm (Fin 5), c ^ 5 = 1 → c ≠ 1 →
    ∃ P : Equiv.Perm (Fin 5), P⁻¹ * c * P = finRotate 5 := by
  decide +kernel

end OMA.A135064

import Mathlib
import W.K3
open Polynomial

namespace OMA.A135064

theorem a5_sub (H : Subgroup (alternatingGroup (Fin 5))) (h15 : 15 ∣ Nat.card H) : H = ⊤ := by
  have hc : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have hmul := H.card_mul_index
  rw [hc] at hmul
  have h15' : 15 ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos h15
  have hidx : H.index ≤ 4 := by
    by_contra! hh
    have := Nat.mul_le_mul h15' (show 5 ≤ H.index by omega)
    omega
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore inferInstance with hb | ht
  · have hinj : Function.Injective
        (MulAction.toPermHom (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5) ⧸ H)) := by
      rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hb]
    have h1 := Nat.card_le_card_of_injective _ hinj
    rw [hc, Nat.card_perm, ← Subgroup.index_eq_card] at h1
    have h2 := Nat.factorial_le hidx
    norm_num [Nat.factorial] at h2
    omega
  · exact top_le_iff.mp (ht ▸ H.normalCore_le)

theorem iso_of_injective (G : Type*) [Group G]
    (f : G →* alternatingGroup (Fin 5)) (hf : Function.Injective f)
    (hdiv : 15 ∣ Nat.card G) : Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hcard := Nat.card_congr (MonoidHom.ofInjective hf).toEquiv
  have htop := a5_sub f.range (hcard ▸ hdiv)
  exact ⟨MulEquiv.ofBijective f ⟨hf, MonoidHom.range_eq_top.mp htop⟩⟩

theorem perm_inj (p : ℚ[X]) :
    Function.Injective (MulAction.toPermHom p.Gal (rootSet p p.SplittingField)) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have h : ∀ x ∈ p.rootSet p.SplittingField, σ x = x := fun x hx => by
    have := congrArg
      (fun π : Equiv.Perm (rootSet p p.SplittingField) => (π ⟨x, hx⟩ : p.SplittingField)) hσ
    exact this
  apply AlgEquiv.coe_toAlgHom_injective
  exact AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet p) (fun x hx => h x hx)

theorem sign_of_fixed {L : Type*} [Field L] [CharZero L] (v : Fin 5 → L)
    (hv : Function.Injective v) (σ : L →+* L) (π : Equiv.Perm (Fin 5))
    (hπ : ∀ i, σ (v i) = v (π i))
    (hfix : σ (Matrix.vandermonde v).det = (Matrix.vandermonde v).det) :
    Equiv.Perm.sign π = 1 := by
  have h1 : σ (Matrix.vandermonde v).det = (Equiv.Perm.sign π : ℤ) * (Matrix.vandermonde v).det := by
    have hm : σ.mapMatrix (Matrix.vandermonde v) = (Matrix.vandermonde v).submatrix π id := by
      ext i j
      simp [Matrix.vandermonde_apply, hπ]
    rw [RingHom.map_det, hm, Matrix.det_permute]
  rw [hfix] at h1
  have h0 : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have h2 : (((Equiv.Perm.sign π : ℤ) : L)) = 1 := by
    have := mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)
    exact_mod_cast this
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · exact h
  · rw [h] at h2; norm_num at h2

end OMA.A135064

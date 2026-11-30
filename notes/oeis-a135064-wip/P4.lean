import Mathlib
import W.P3
open Polynomial

namespace OMA.A135064

/-- an affine relabelling of Z/5 preserves the pentagon sum -/
theorem pent_affine {L : Type*} [CommRing L] (w : Fin 5 → L) (h : Equiv.Perm (Fin 5))
    (hh : (∀ i, h i = h 0 + i) ∨ (∀ i, h i = h 0 - i)) :
    ∑ i : Fin 5, w (h i) * w (h (i + 1)) = ∑ i : Fin 5, w i * w (i + 1) := by
  rcases hh with hh | hh
  · refine Fintype.sum_equiv (Equiv.addLeft (h 0)) _ _ (fun i => ?_)
    rw [hh i, hh (i + 1)]
    simp [add_assoc]
  · refine Fintype.sum_equiv ((Equiv.addRight 1).trans (Equiv.subLeft (h 0))) _ _ (fun i => ?_)
    rw [hh i, hh (i + 1)]
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.subLeft_apply]
    have key : ∀ a i : Fin 5, a - (i + 1) + 1 = a - i := by decide
    rw [key, mul_comm]

open OMA.S_oeis_a135064 in
theorem resolvent_root (n m : ℕ) (hn : 0 < n) (hm : n ^ 2 + 4 = 5 * m ^ 2)
    (hirr : Irreducible (quintic n)) (h3 : ¬ 3 ∣ Nat.card (quintic n).Gal) :
    ∃ t : ℚ, t ^ 6 - 6000 * (n : ℚ) ^ 2 * t ^ 2 - 36000 * (n : ℚ) ^ 2 * (m : ℚ) * t
      - 10000 * (n : ℚ) ^ 4 = 0 := by
  obtain ⟨v, Φ, hΦinj, hΦ, hsign, hP, hsep⟩ := perm_rep n m hn hm
  have hgal : IsGalois ℚ (quintic n).SplittingField :=
    @IsGalois.of_separable_splitting_field ℚ _ (quintic n).SplittingField _ _ (quintic n)
      (Polynomial.IsSplittingField.splittingField (quintic n)) hsep
  have h5 : 5 ∣ Nat.card (quintic n).Gal := by
    have := Gal.prime_degree_dvd_card hirr (by rw [quintic_natDegree]; norm_num)
    rwa [quintic_natDegree] at this
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨ρ, hρ⟩ := exists_prime_orderOf_dvd_card' (G := (quintic n).Gal) 5 h5
  have no3 : ∀ τ : (quintic n).Gal, τ ^ 3 = 1 → τ = 1 := by
    intro τ hτ
    have hd : orderOf τ ∣ 3 := orderOf_dvd_of_pow_eq_one hτ
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hd with h | h
    · exact orderOf_eq_one_iff.mp h
    · exact absurd (h ▸ orderOf_dvd_natCard τ) h3
  have hc5 : (Φ ρ) ^ 5 = 1 := by
    have : ρ ^ 5 = 1 := hρ ▸ pow_orderOf_eq_one ρ
    rw [← map_pow, this, map_one]
  have hc1 : Φ ρ ≠ 1 := by
    intro h
    have : ρ = 1 := hΦinj (h.trans (map_one Φ).symm)
    rw [this, orderOf_one] at hρ
    norm_num at hρ
  obtain ⟨P, hPc⟩ := conj_dec (Φ ρ) hc5 hc1
  -- conjugated representation
  let Φ' : (quintic n).Gal →* Equiv.Perm (Fin 5) := (MulAut.conj P⁻¹).toMonoidHom.comp Φ
  have hΦ'app : ∀ σ, Φ' σ = P⁻¹ * Φ σ * P := by
    intro σ; simp [Φ']
  have hΦ'inj : Function.Injective Φ' := (MulAut.conj P⁻¹).injective.comp hΦinj
  have hrot : Φ' ρ = finRotate 5 := by rw [hΦ'app, hPc]
  let w : Fin 5 → (quintic n).SplittingField := fun i => v (P i)
  have hw : ∀ (σ : (quintic n).Gal) (i : Fin 5), σ (w i) = w (Φ' σ i) := by
    intro σ i
    simp [w, hΦ'app, hΦ]
  have haff : ∀ σ : (quintic n).Gal,
      (∀ i, Φ' σ i = Φ' σ 0 + i) ∨ (∀ i, Φ' σ i = Φ' σ 0 - i) := by
    intro σ
    apply d5_dec
    · rw [hΦ'app, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hsign,
        mul_one, Int.units_mul_self]
    · intro j hj
      rw [← hrot, ← map_pow, ← map_mul] at hj ⊢
      rw [← map_pow] at hj
      have := no3 _ (hΦ'inj (hj.trans (map_one Φ').symm))
      rw [this, map_one]
  -- the pentagon sum is fixed, hence rational
  have hθfix : ∀ σ : (quintic n).Gal, σ (∑ i : Fin 5, w i * w (i + 1)) = ∑ i : Fin 5, w i * w (i + 1) := by
    intro σ
    rw [map_sum]
    simp only [map_mul, hw]
    exact pent_affine w (Φ' σ) (haff σ)
  obtain ⟨q, hq⟩ := (@IsGalois.mem_range_algebraMap_iff_fixed ℚ _ _ _ _ hgal _
    (∑ i : Fin 5, w i * w (i + 1))).mpr (fun σ => hθfix σ)
  -- Vieta and the resolvent identity
  have hPw : (quintic n).map (algebraMap ℚ (quintic n).SplittingField) =
      (X - C (w 0)) * (X - C (w 1)) * (X - C (w 2)) * (X - C (w 3)) * (X - C (w 4)) := by
    rw [hP, ← Equiv.prod_comp P, Fin.prod_univ_five]
  have hPw' := hPw
  rw [quintic_map] at hPw'
  obtain ⟨v1, v2, v3, v4, v5⟩ := vieta _ _ _ _ _ _ hPw'
  have hid := pent_id (w 0) (w 1) (w 2) (w 3) (w 4) v1 v2 v4
  rw [v3, v5] at hid
  have hθ : w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 4 * w 0 =
      algebraMap ℚ (quintic n).SplittingField q := by
    rw [hq, Fin.sum_univ_five]; rfl
  rw [hθ] at hid
  have hδ := delta_sq n hn (w 0) (w 1) (w 2) (w 3) (w 4) hPw
  have hδ' : ((w 0 - w 1) * (w 0 - w 2) * (w 0 - w 3) * (w 0 - w 4) * (w 1 - w 2) * (w 1 - w 3) *
      (w 1 - w 4) * (w 2 - w 3) * (w 2 - w 4) * (w 3 - w 4)) ^ 2 =
      (algebraMap ℚ (quintic n).SplittingField (36000 * (n : ℚ) ^ 2 * (m : ℚ))) ^ 2 := by
    rw [hδ, ← map_pow]
    congr 1
    have : ((n:ℚ)) ^ 2 + 4 = 5 * (m:ℚ) ^ 2 := by exact_mod_cast hm
    rw [this]; ring
  have hinj := (algebraMap ℚ (quintic n).SplittingField).injective
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hδ' with h | h
  · rw [h] at hid
    refine ⟨q, hinj ?_⟩
    rw [map_zero, ← hid]
    simp only [map_sub, map_mul, map_pow, map_natCast, map_ofNat]
    ring
  · rw [h] at hid
    refine ⟨-q, hinj ?_⟩
    rw [map_zero, ← hid]
    simp only [map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_neg]
    ring

end OMA.A135064

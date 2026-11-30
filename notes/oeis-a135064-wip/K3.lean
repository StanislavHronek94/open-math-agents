import Mathlib
import W.K2
open Polynomial

namespace OMA.A135064

theorem ten_ne {L : Type*} [Field L] (a b c d e : L)
    (h : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0) :
    [a, b, c, d, e].Nodup := by
  simp only [mul_ne_zero_iff, sub_ne_zero] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem arith (n : ℕ) (hn : 0 < n) (q : ℚ)
    (hq2 : q ^ 2 = 259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) : ∃ m : ℕ, n ^ 2 + 4 = 5 * m ^ 2 := by
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : IsSquare ((5 * (n ^ 2 + 4) : ℕ) : ℚ) := by
    refine ⟨q / (7200 * n ^ 2), ?_⟩
    rw [div_mul_div_comm, eq_div_iff (by positivity)]
    push_cast
    linear_combination -hq2
  rw [Rat.isSquare_natCast_iff] at h1
  obtain ⟨s, hs⟩ := h1
  have h5 : 5 ∣ s := by
    have : 5 ∣ s * s := ⟨_, hs.symm⟩
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp this with h | h <;> exact h
  obtain ⟨m, rfl⟩ := h5
  exact ⟨m, by nlinarith⟩

open OMA.S_oeis_a135064 in
theorem separable_and_delta (n : ℕ) (hn : 0 < n) :
    (quintic n).Separable ∧ ∃ δ : (quintic n).SplittingField,
      δ ^ 2 = algebraMap ℚ _ (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) := by
  obtain ⟨a, b, c, d, e, hP, hr⟩ := five_roots _ ((quintic_monic n).map _)
    (SplittingField.splits (quintic n))
    (by rw [(quintic_monic n).natDegree_map, quintic_natDegree])
  have hsq := delta_sq n hn a b c d e hP
  refine ⟨?_, _, hsq⟩
  have hD : (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ≠ 0 := by positivity
  have h0 : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    apply hD
    apply (algebraMap ℚ (quintic n).SplittingField).injective
    rw [← hsq]; simp
  have hnd := (nodup_roots_iff_of_splits (Polynomial.map_ne_zero (quintic_monic n).ne_zero)
      (SplittingField.splits (quintic n))).mp (hr ▸ Multiset.coe_nodup.mpr (ten_ne a b c d e h0))
  exact (Polynomial.separable_map _).mp hnd

open OMA.S_oeis_a135064 in
/-- KILL TEST: A5 Galois group forces the Pell condition. -/
theorem gal_imp_sq (n : ℕ) (hn : 0 < n)
    (h : Nonempty ((quintic n).Gal ≃* alternatingGroup (Fin 5))) :
    ∃ m : ℕ, n ^ 2 + 4 = 5 * m ^ 2 := by
  obtain ⟨e⟩ := h
  obtain ⟨hsep, δ, hsq⟩ := separable_and_delta n hn
  have : IsGalois ℚ (quintic n).SplittingField :=
    @IsGalois.of_separable_splitting_field ℚ _ (quintic n).SplittingField _ _ (quintic n)
      (Polynomial.IsSplittingField.splittingField (quintic n)) hsep
  let H : Subgroup (quintic n).Gal := MulAction.stabilizer (quintic n).Gal δ
  have hidx : H.index ≤ 2 := by
    rw [MulAction.index_stabilizer]
    refine (Set.ncard_le_ncard (t := {δ, -δ}) ?_ (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
    rintro _ ⟨σ, rfl⟩
    have h2 : (σ • δ) ^ 2 = δ ^ 2 := by
      change (σ δ) ^ 2 = _
      rw [← map_pow, hsq]
      exact AlgEquiv.commutes σ _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h <;> simp [h]
  have hT := no_index_two e H hidx
  have hfix : ∀ σ : (quintic n).Gal, σ • δ = δ := fun σ => by
    have : σ ∈ H := hT ▸ Subgroup.mem_top σ
    exact MulAction.mem_stabilizer_iff.mp this
  obtain ⟨q, hq⟩ := (@IsGalois.mem_range_algebraMap_iff_fixed ℚ _ _ _ _ this _ δ).mpr (fun σ => hfix σ)
  refine arith n hn q ((algebraMap ℚ (quintic n).SplittingField).injective ?_)
  rw [map_pow]
  exact (congrArg (· ^ 2) hq).trans hsq

end OMA.A135064

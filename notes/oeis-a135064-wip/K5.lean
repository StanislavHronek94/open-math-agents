import Mathlib
import W.K4
open Polynomial

namespace OMA.A135064

theorem neg10 {R : Type*} [CommRing R] (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : R) :
    (-x1) * ((-x2) * ((-x3) * (-x4))) * ((-x5) * ((-x6) * (-x7)) * ((-x8) * (-x9) * (-x10))) =
      x1 * x2 * x3 * x4 * x5 * x6 * x7 * x8 * x9 * x10 := by
  ring

theorem vdm5 {R : Type*} [CommRing R] (a b c d e : R) :
    (Matrix.vandermonde ![a, b, c, d, e]).det =
      (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) := by
  rw [Matrix.det_vandermonde]
  simp [Fin.prod_univ_succ, Fin.prod_Ioi_succ]
  rw [← neg10 (a-b) (a-c) (a-d) (a-e) (b-c) (b-d) (b-e) (c-d) (c-e) (d-e)]
  simp only [neg_sub]

open OMA.S_oeis_a135064 in
theorem setup (n : ℕ) (hn : 0 < n) : ∃ a b c d e : (quintic n).SplittingField,
    ((quintic n).map (algebraMap ℚ (quintic n).SplittingField)).roots = ↑[a, b, c, d, e] ∧
    (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 ∧
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      algebraMap ℚ _ (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ∧
    (quintic n).Separable := by
  obtain ⟨a, b, c, d, e, hP, hr⟩ := five_roots _ ((quintic_monic n).map _)
    (SplittingField.splits (quintic n))
    (by rw [(quintic_monic n).natDegree_map, quintic_natDegree])
  have hsq := delta_sq n hn a b c d e hP
  have hD : (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ≠ 0 := by positivity
  have h0 : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    apply hD
    apply (algebraMap ℚ (quintic n).SplittingField).injective
    rw [← hsq]; simp
  refine ⟨a, b, c, d, e, hr, h0, hsq, ?_⟩
  have hnd := (nodup_roots_iff_of_splits (Polynomial.map_ne_zero (quintic_monic n).ne_zero)
      (SplittingField.splits (quintic n))).mp (hr ▸ Multiset.coe_nodup.mpr (ten_ne a b c d e h0))
  exact (Polynomial.separable_map _).mp hnd

open OMA.S_oeis_a135064 in
/-- Square discriminant + irreducible + order divisible by 3 gives A5. -/
theorem lucas_gal (n m : ℕ) (hn : 0 < n) (hm : n ^ 2 + 4 = 5 * m ^ 2)
    (hirr : Irreducible (quintic n)) (h3 : 3 ∣ Nat.card (quintic n).Gal) :
    Nonempty ((quintic n).Gal ≃* alternatingGroup (Fin 5)) := by
  classical
  obtain ⟨a, b, c, d, e, hr, h0, hsq, hsep⟩ := setup n hn
  have hne := h0
  simp only [mul_ne_zero_iff, sub_ne_zero] at hne
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3'⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hne
  let v : Fin 5 → (quintic n).SplittingField := ![a, b, c, d, e]
  have hvinj : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v, eq_comm]
  have hmem : ∀ i, v i ∈ (quintic n).rootSet (quintic n).SplittingField := by
    intro i
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
    unfold aroots
    rw [hr]
    fin_cases i <;> simp [v]
  have hsurj : ∀ x ∈ (quintic n).rootSet (quintic n).SplittingField, ∃ i, v i = x := by
    intro x hx
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] at hx
    unfold aroots at hx
    rw [hr] at hx
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  let F : Fin 5 ≃ (quintic n).rootSet (quintic n).SplittingField :=
    Equiv.ofBijective (fun i => ⟨v i, hmem i⟩)
      ⟨fun i j h => hvinj (Subtype.ext_iff.mp h),
       fun ⟨x, hx⟩ => by obtain ⟨i, hi⟩ := hsurj x hx; exact ⟨i, Subtype.ext hi⟩⟩
  let Φ : (quintic n).Gal →* Equiv.Perm (Fin 5) :=
    (F.symm.permCongrHom.toMonoidHom).comp
      (MulAction.toPermHom (quintic n).Gal ((quintic n).rootSet (quintic n).SplittingField))
  have hΦ : ∀ (σ : (quintic n).Gal) (i : Fin 5), v (Φ σ i) = σ (v i) := by
    intro σ i
    have : F (Φ σ i) = σ • F i := by simp [Φ, Equiv.permCongrHom]
    exact congrArg Subtype.val this
  have hΦinj : Function.Injective Φ :=
    (F.symm.permCongrHom.injective).comp (perm_inj (quintic n))
  -- the Vandermonde determinant is rational
  have hdet : (Matrix.vandermonde v).det ^ 2 =
      (algebraMap ℚ (quintic n).SplittingField (7200 * (n:ℚ) ^ 2 * (5 * m))) ^ 2 := by
    rw [vdm5, hsq, ← map_pow]
    congr 1
    have : ((n:ℚ)) ^ 2 + 4 = 5 * (m:ℚ) ^ 2 := by exact_mod_cast hm
    rw [this]; ring
  have hfix : ∀ σ : (quintic n).Gal, σ (Matrix.vandermonde v).det = (Matrix.vandermonde v).det := by
    intro σ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet with h | h
    · rw [h]; exact AlgEquiv.commutes σ _
    · rw [h, map_neg]; congr 1; exact AlgEquiv.commutes σ _
  have hsign : ∀ σ : (quintic n).Gal, Equiv.Perm.sign (Φ σ) = 1 := fun σ =>
    sign_of_fixed v hvinj (σ : (quintic n).SplittingField ≃ₐ[ℚ] (quintic n).SplittingField).toRingEquiv.toRingHom
      (Φ σ) (fun i => (hΦ σ i).symm) (hfix σ)
  let Ψ : (quintic n).Gal →* alternatingGroup (Fin 5) :=
    Φ.codRestrict _ (fun σ => Equiv.Perm.mem_alternatingGroup.mpr (hsign σ))
  have hΨ : Function.Injective Ψ := by
    intro x y h
    exact hΦinj (congrArg Subtype.val h)
  have h5' : 5 ∣ Nat.card (quintic n).Gal := by
    have := Gal.prime_degree_dvd_card hirr (by rw [quintic_natDegree]; norm_num)
    rwa [quintic_natDegree] at this
  exact iso_of_injective _ Ψ hΨ (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3 h5')

end OMA.A135064

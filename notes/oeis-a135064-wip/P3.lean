import Mathlib
import W.K8
import W.K6
import W.P1
import W.P2
open Polynomial

namespace OMA.A135064

theorem vieta {K : Type*} [Field K] [CharZero K] (n a b c d e : K)
    (hP : (X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) : K[X]) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    a + b + c + d + e = 0 ∧
    a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e = 0 ∧
    a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e = 10 * n ∧
    a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e = 0 ∧
    a*b*c*d*e = 24 * n := by
  have ev : ∀ t : K, t ^ 5 - 10 * n * t ^ 2 - 24 * n = (t - a) * (t - b) * (t - c) * (t - d) * (t - e) := by
    intro t
    have := congrArg (fun q : K[X] => q.eval t) hP
    simpa using this
  have e0 := ev 0
  have e1 := ev 1
  have e1' := ev (-1)
  have e2 := ev 2
  have e2' := ev (-2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (1/4 : K) * e0 - (1/6 : K) * e1 - (1/6 : K) * e1' + (1/24 : K) * e2 + (1/24 : K) * e2'
  · linear_combination (1/6 : K) * e1 - (1/6 : K) * e1' - (1/12 : K) * e2 + (1/12 : K) * e2'
  · linear_combination (-5/4 : K) * e0 + (2/3 : K) * e1 + (2/3 : K) * e1' - (1/24 : K) * e2 - (1/24 : K) * e2'
  · linear_combination (-2/3 : K) * e1 + (2/3 : K) * e1' + (1/12 : K) * e2 - (1/12 : K) * e2'
  · linear_combination e0

open OMA.S_oeis_a135064 in
theorem perm_rep (n m : ℕ) (hn : 0 < n) (hm : n ^ 2 + 4 = 5 * m ^ 2) :
    ∃ (v : Fin 5 → (quintic n).SplittingField) (Φ : (quintic n).Gal →* Equiv.Perm (Fin 5)),
      Function.Injective Φ ∧
      (∀ (σ : (quintic n).Gal) (i : Fin 5), v (Φ σ i) = σ (v i)) ∧
      (∀ σ : (quintic n).Gal, Equiv.Perm.sign (Φ σ) = 1) ∧
      (quintic n).map (algebraMap ℚ (quintic n).SplittingField) = ∏ i : Fin 5, (X - C (v i)) ∧
      (quintic n).Separable := by
  classical
  obtain ⟨a, b, c, d, e, hP, hr⟩ := five_roots _ ((quintic_monic n).map _)
    (SplittingField.splits (quintic n))
    (by rw [(quintic_monic n).natDegree_map, quintic_natDegree])
  have hr : ((quintic n).map (algebraMap ℚ (quintic n).SplittingField)).roots =
      ↑[a, b, c, d, e] := hr
  have hP : (quintic n).map (algebraMap ℚ (quintic n).SplittingField) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e) := hP
  have hsq := delta_sq n hn a b c d e hP
  have hD : (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) ≠ 0 := by positivity
  have h0 : (a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e) ≠ 0 := by
    intro h0
    rw [h0] at hsq
    apply hD
    apply (algebraMap ℚ (quintic n).SplittingField).injective
    rw [← hsq]; simp
  have hsep : (quintic n).Separable := by
    have hnd := (nodup_roots_iff_of_splits (Polynomial.map_ne_zero (quintic_monic n).ne_zero)
      (SplittingField.splits (quintic n))).mp (hr ▸ Multiset.coe_nodup.mpr (ten_ne a b c d e h0))
    exact (Polynomial.separable_map _).mp hnd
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
  refine ⟨v, Φ, hΦinj, hΦ, hsign, ?_, hsep⟩
  rw [hP, Fin.prod_univ_five]
  rfl

end OMA.A135064

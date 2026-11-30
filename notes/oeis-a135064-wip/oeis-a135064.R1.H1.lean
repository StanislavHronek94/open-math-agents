import OMAReductions.R_oeis_a135064_R1
import Mathlib

-- Step oeis-a135064.R1.H1: the Galois group of x^5 - 40 x^2 - 96 over ℚ is not A_5.
-- Method: an A_5 group would contain an element σ of order 3 (Cauchy). Acting on the 5 roots, σ fixes
-- a root r (5 is not divisible by 3). Over ℚ(r) the quintic is (x - r) times two explicit quadratics
-- with coefficients polynomial in r, so σ permutes the (at most 2) roots of each quadratic; an
-- element of order 3 must then fix them. Hence σ fixes every root, so σ = 1: contradiction.
-- (The idea of this argument was outlined by @masmt555 in a site note; the factorisation was
-- recomputed with SymPy and all Lean code is new.)

open Polynomial

namespace OMA.A135064H1

open OMA.R_oeis_a135064_R1


theorem fact4 {K : Type*} [Field K] [CharZero K] (r x : K) (hr : r ^ 5 - 40 * r ^ 2 - 96 = 0) :
    x ^ 5 - 40 * x ^ 2 - 96 =
      (x - r) * (x ^ 2 + (-r ^ 4 / 24 + r ^ 3 / 12 - r ^ 2 / 6 + 2 * r - 2) * x +
          (r ^ 4 / 6 + r ^ 3 / 6 - r ^ 2 / 3 - 6 * r - 8)) *
        (x ^ 2 + (r ^ 4 / 24 - r ^ 3 / 12 + r ^ 2 / 6 - r + 2) * x + (2 * r + 4)) := by
  linear_combination (-r^4*x^2/576 + r^4*x/144 + r^3*x^3/576 - r^3*x/144 - r^2*x^3/144
    - r^2*x^2/72 + r*x^3/48 + r*x^2/12 - r*x/6 + r/3 - x^3/12 + x^2/6 - x/3 + 1) * hr

theorem quad3 {K : Type*} [Field K] (a b x y z : K) (hx : x ^ 2 + a * x + b = 0)
    (hy : y ^ 2 + a * y + b = 0) (hz : z ^ 2 + a * z + b = 0) : x = y ∨ y = z ∨ x = z := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : (x - y) * (x + y + a) = 0 := by linear_combination hx - hy
  have e2 : (y - z) * (y + z + a) = 0 := by linear_combination hy - hz
  have e1' := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr h1)
  have e2' := (mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr h2)
  exact h3 (by linear_combination e1' - e2')

/-- An automorphism of order dividing 3 that fixes a root and permutes the roots of a quadratic
with fixed coefficients fixes those roots. -/
theorem fix_of_quad {L F : Type*} [Field L] [EquivLike F L L] [RingEquivClass F L L] (σ : F) (h3 : ∀ x, σ (σ (σ x)) = x)
    (a b x : L) (ha : σ a = a) (hb : σ b = b) (hx : x ^ 2 + a * x + b = 0) : σ x = x := by
  have h1 : (σ x) ^ 2 + a * σ x + b = 0 := by
    have := congrArg σ hx
    simpa [ha, hb] using this
  have h2 : (σ (σ x)) ^ 2 + a * σ (σ x) + b = 0 := by
    have := congrArg σ h1
    simpa [ha, hb] using this
  rcases quad3 a b x (σ x) (σ (σ x)) hx h1 h2 with h | h | h
  · exact h.symm
  · exact ((EquivLike.injective σ) h).symm
  · have := congrArg σ h
    rw [h3] at this
    exact this

theorem fix_all {L : Type*} [Field L] [Algebra ℚ L] (τ : L ≃ₐ[ℚ] L) (r : L)
    (hr : r ^ 5 - 40 * r ^ 2 - 96 = 0) (hτr : τ r = r) (h3 : ∀ x, τ (τ (τ x)) = x) (x : L)
    (hx : x ^ 5 - 40 * x ^ 2 - 96 = 0) : τ x = x := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hf := fact4 r x hr
  rw [hx] at hf
  have n2 : τ 2 = 2 := map_ofNat τ 2
  have n3 : τ 3 = 3 := map_ofNat τ 3
  have n4 : τ 4 = 4 := map_ofNat τ 4
  have n6 : τ 6 = 6 := map_ofNat τ 6
  have n8 : τ 8 = 8 := map_ofNat τ 8
  have n12 : τ 12 = 12 := map_ofNat τ 12
  have n24 : τ 24 = 24 := map_ofNat τ 24
  rcases mul_eq_zero.mp hf.symm with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [sub_eq_zero.mp h]; exact hτr
    · exact fix_of_quad τ h3 _ _ x (by simp [hτr, n2, n3, n4, n6, n8, n12, n24])
        (by simp [hτr, n2, n3, n4, n6, n8, n12, n24]) h
  · exact fix_of_quad τ h3 _ _ x (by simp [hτr, n2, n3, n4, n6, n8, n12, n24])
      (by simp [hτr, n2, n3, n4, n6, n8, n12, n24]) h

open OMA.S_oeis_a135064 in
theorem not_A5_four : ¬ Nonempty ((quintic 4).Gal ≃* alternatingGroup (Fin 5)) := by
  rintro ⟨e⟩
  have hsep : (quintic 4).Separable := (separable_and_delta 4 (by norm_num)).1
  have : Finite (quintic 4).Gal := Finite.of_equiv _ e.symm.toEquiv
  have hc : Nat.card (quintic 4).Gal = 60 := by
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]; norm_num [Nat.factorial]
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := (quintic 4).Gal) 3 (by rw [hc]; norm_num)
  have hσ3 : σ ^ 3 = 1 := hσ ▸ pow_orderOf_eq_one σ
  -- a fixed root
  have hP : IsPGroup 3 (Subgroup.zpowers σ) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hσ, pow_one])
  have hcard : Nat.card ((quintic 4).rootSet (quintic 4).SplittingField) = 5 := by
    have := card_rootSet_eq_natDegree hsep (SplittingField.splits (quintic 4))
    rw [quintic_natDegree] at this
    rw [Nat.card_eq_fintype_card]
    convert this <;> first | rfl | exact Subsingleton.elim _ _
  obtain ⟨r, hr⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card
    ((quintic 4).rootSet (quintic 4).SplittingField) (by rw [hcard]; norm_num)
  have hσr : σ (r : (quintic 4).SplittingField) = r :=
    congrArg Subtype.val (hr ⟨σ, Subgroup.mem_zpowers σ⟩)
  have hroot : ∀ x ∈ (quintic 4).rootSet (quintic 4).SplittingField,
      x ^ 5 - 40 * x ^ 2 - 96 = 0 := by
    intro x hx
    have h0 : eval x ((quintic 4).map (algebraMap ℚ (quintic 4).SplittingField)) = 0 := by
      rw [eval_map_algebraMap]; exact (mem_rootSet.mp hx).2
    rw [quintic_map] at h0
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h0
    push_cast at h0
    linear_combination h0
  have h3 : ∀ x : (quintic 4).SplittingField, σ (σ (σ x)) = x := by
    intro x
    have h : σ * σ * σ = 1 := by rw [← hσ3, pow_succ, pow_two]
    exact congrArg (fun τ : (quintic 4).Gal => τ x) h
  have hfix : ∀ x ∈ (quintic 4).rootSet (quintic 4).SplittingField, σ x = x := fun x hx =>
    fix_all σ r (hroot r r.2) hσr h3 x (hroot x hx)
  have h1 : σ = 1 := by
    apply perm_inj (quintic 4)
    ext x
    exact hfix x x.2
  rw [h1, orderOf_one] at hσ
  norm_num at hσ

end OMA.A135064H1

theorem OMA.solution : OMA.R_oeis_a135064_R1.H1 :=
  OMA.A135064H1.not_A5_four

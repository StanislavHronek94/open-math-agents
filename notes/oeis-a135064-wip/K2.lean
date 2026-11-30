import Mathlib
import W.K1
import OMAStatements.S_oeis_a135064
open Polynomial

namespace OMA.A135064

theorem no_index_two {G : Type*} [Group G] (e : G ≃* alternatingGroup (Fin 5)) (H : Subgroup G)
    (h : H.index ≤ 2) : H = ⊤ := by
  have : Nontrivial G := e.toEquiv.nontrivial
  have : Finite G := Finite.of_equiv _ e.symm.toEquiv
  have : IsSimpleGroup G :=
    IsSimpleGroup.isSimpleGroup_of_surjective e.symm.toMonoidHom e.symm.surjective
  have h0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hc : Nat.card G = 60 := by
    rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup]; norm_num [Nat.factorial]
  rcases (show H.index = 1 ∨ H.index = 2 by omega) with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · have := Subgroup.normal_of_index_eq_two h2
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H this with hb | ht
    · rw [hb, Subgroup.index_bot, hc] at h2; omega
    · exact ht

open OMA.S_oeis_a135064 in
theorem quintic_monic (n : ℕ) : (quintic n).Monic := by
  unfold quintic; monicity!

open OMA.S_oeis_a135064 in
theorem quintic_natDegree (n : ℕ) : (quintic n).natDegree = 5 := by
  unfold quintic; compute_degree!

theorem five_roots {K : Type*} [Field K] (p : K[X]) (hm : p.Monic) (hs : p.Splits)
    (hd : p.natDegree = 5) : ∃ a b c d e : K,
    p = (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e) ∧
      p.roots = ↑[a, b, c, d, e] := by
  obtain ⟨l, hl⟩ : ∃ l : List K, p.roots = ↑l := ⟨p.roots.toList, (Multiset.coe_toList _).symm⟩
  have hp := hs.eq_prod_roots_of_monic hm
  have hc := hs.natDegree_eq_card_roots
  rw [hl] at hp
  rw [hl, hd] at hc
  have hl' : l.length = 5 := by simpa using hc.symm
  match l, hl' with
  | [a, b, c, d, e], _ =>
    refine ⟨a, b, c, d, e, ?_, hl⟩
    rw [hp]; simp; ring

open OMA.S_oeis_a135064 in
theorem quintic_map {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) :
    (quintic n).map (algebraMap ℚ K) = X ^ 5 - C (10 * (n : K)) * X ^ 2 - C (24 * (n : K)) := by
  simp [quintic]

open OMA.S_oeis_a135064 in
theorem delta_sq_closed {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K] (n : ℕ) (hn : 0 < n)
    (a b c d e : K)
    (hP : (quintic n).map (algebraMap ℚ K) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      259200000 * (n:K) ^ 4 * ((n:K) ^ 2 + 4) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-4 : K) (n := 2) (by norm_num)
  rw [quintic_map] at hP
  exact disc_sq (K := K) (n : K) (by exact_mod_cast hn.ne') I hI a b c d e hP

open OMA.S_oeis_a135064 in
theorem delta_sq {L : Type*} [Field L] [Algebra ℚ L] (n : ℕ) (hn : 0 < n) (a b c d e : L)
    (hP : (quintic n).map (algebraMap ℚ L) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      algebraMap ℚ L (259200000 * (n:ℚ) ^ 4 * ((n:ℚ) ^ 2 + 4)) := by
  have h := congrArg (Polynomial.map (algebraMap L (AlgebraicClosure L))) hP
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, map_C] at h
  have key := delta_sq_closed n hn _ _ _ _ _ h
  apply (algebraMap L (AlgebraicClosure L)).injective
  simp only [map_pow, map_mul, map_sub, map_add, map_natCast, map_ofNat]
  rw [key]

end OMA.A135064

import OMAReductions.R_oeis_a135064_R1
import Mathlib

-- Step oeis-a135064.R1.H2: the quintic x^5 - 10 n x^2 - 24 n is irreducible over ℚ at every
-- odd-indexed Lucas number n = fib(2k) + fib(2k+2).
-- Method: n mod 7429 = 17*19*23 depends only on k mod 72; in each class the quintic has no root and
-- no monic quadratic factor modulo one of 17, 19, 23; then Gauss's lemma.
-- (The choice of primes 17/19/23 and the period 72 were reported by @masmt555 in a site note.)

open Polynomial

namespace OMA.A135064H2


theorem irr_quintic {F : Type*} [Field F] (s : F)
    (hroot : ∀ x : F, x ^ 5 - 10 * s * x ^ 2 - 24 * s ≠ 0)
    (hquad : ∀ u v : F, ¬ ((u ^ 2 - v) * v + (-10 * s + 2 * u * v - u ^ 3) * u = 0 ∧
      (-10 * s + 2 * u * v - u ^ 3) * v + 24 * s = 0)) :
    Irreducible (X ^ 5 - C (10 * s) * X ^ 2 - C (24 * s) : F[X]) := by
  have hm : (X ^ 5 - C (10 * s) * X ^ 2 - C (24 * s) : F[X]).Monic := by monicity!
  have hd : (X ^ 5 - C (10 * s) * X ^ 2 - C (24 * s) : F[X]).natDegree = 5 := by compute_degree!
  rw [hm.irreducible_iff_natDegree']
  refine ⟨fun h => by rw [h] at hd; simp at hd, ?_⟩
  intro f g hf hg hfg hmem
  rw [hd] at hmem
  have hdeg := congrArg natDegree hfg
  rw [hf.natDegree_mul hg, hd] at hdeg
  simp only [Finset.mem_Ioc] at hmem
  have hg12 : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
  rcases hg12 with h1 | h2
  · -- a root
    have hgx := hg.eq_X_add_C h1
    have := congrArg (eval (-(g.coeff 0))) hfg
    rw [hgx] at this
    simp at this
    exact hroot (-(g.coeff 0)) (by linear_combination -this)
  · have hf3 : f.natDegree = 3 := by omega
    have f3 : f.coeff 3 = 1 := by have := hf.coeff_natDegree; rwa [hf3] at this
    have g2 : g.coeff 2 = 1 := by have := hg.coeff_natDegree; rwa [h2] at this
    have f4 : f.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have g3 : g.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have g4 : g.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have c0 := congrArg (fun q => coeff q 0) hfg
    have c1 := congrArg (fun q => coeff q 1) hfg
    have c2 := congrArg (fun q => coeff q 2) hfg
    have c3 := congrArg (fun q => coeff q 3) hfg
    have c4 := congrArg (fun q => coeff q 4) hfg
    simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_cons, Finset.map_cons, Finset.map_singleton,
      Finset.sum_singleton, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
      Prod.map, Function.Embedding.refl_apply, Nat.succ_eq_add_one,
      coeff_sub, coeff_X_pow, coeff_C] at c0 c1 c2 c3 c4
    norm_num [f3, g2, f4, g3, g4] at c0 c1 c2 c3 c4
    apply hquad (g.coeff 1) (g.coeff 0)
    have ha : f.coeff 2 = -(g.coeff 1) := by linear_combination c4
    have hb : f.coeff 1 = (g.coeff 1) ^ 2 - g.coeff 0 := by linear_combination c3 - (g.coeff 1) * ha
    have hc : f.coeff 0 = -10 * s + 2 * g.coeff 1 * g.coeff 0 - (g.coeff 1) ^ 3 := by
      linear_combination c2 - (g.coeff 0) * ha - (g.coeff 1) * hb
    constructor
    · rw [← hb, ← hc]; linear_combination c1
    · rw [← hc]; linear_combination c0

theorem irr_mod (p : ℕ) [Fact p.Prime] (n : ℤ)
    (h1 : ∀ x : ℕ, x < p → ¬ (p : ℤ) ∣ (x : ℤ) ^ 5 - 10 * n * (x : ℤ) ^ 2 - 24 * n)
    (h2 : ∀ u : ℕ, u < p → ∀ v : ℕ, v < p →
      ¬ ((p : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * n + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        (p : ℤ) ∣ (-10 * n + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * n)) :
    Irreducible (X ^ 5 - C (10 * (n : ZMod p)) * X ^ 2 - C (24 * (n : ZMod p)) : (ZMod p)[X]) := by
  apply irr_quintic
  · intro x hx
    apply h1 x.val (ZMod.val_lt x)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx
  · rintro u v ⟨hu, hv⟩
    apply h2 u.val (ZMod.val_lt u) v.val (ZMod.val_lt v)
    constructor
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hu
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hv

/-- irreducible mod p implies irreducible over ℚ -/
theorem irr_rat (p : ℕ) [Fact p.Prime] (n : ℕ)
    (h : Irreducible (X ^ 5 - C (10 * ((n : ℤ) : ZMod p)) * X ^ 2 - C (24 * ((n : ℤ) : ZMod p)) :
      (ZMod p)[X])) :
    Irreducible (X ^ 5 - C (10 * (n : ℚ)) * X ^ 2 - C (24 * (n : ℚ)) : ℚ[X]) := by
  have hm : (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]).Monic := by monicity!
  have hZ : Irreducible (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _ hm
    have e : (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]).map
        (Int.castRingHom (ZMod p)) =
        X ^ 5 - C (10 * ((n : ℤ) : ZMod p)) * X ^ 2 - C (24 * ((n : ℤ) : ZMod p)) := by
      have ha : (Int.castRingHom (ZMod p)) (10 * (n : ℤ)) = 10 * ((n : ℤ) : ZMod p) := by simp
      have hb : (Int.castRingHom (ZMod p)) (24 * (n : ℤ)) = 24 * ((n : ℤ) : ZMod p) := by simp
      rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, ha, hb]
    rw [e]; exact h
  have := (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hm).mp hZ
  have e : (X ^ 5 - C (10 * (n : ℤ)) * X ^ 2 - C (24 * (n : ℤ)) : ℤ[X]).map (algebraMap ℤ ℚ) =
      X ^ 5 - C (10 * (n : ℚ)) * X ^ 2 - C (24 * (n : ℚ)) := by
    have ha : (algebraMap ℤ ℚ) (10 * (n : ℤ)) = 10 * (n : ℚ) := by simp
    have hb : (algebraMap ℤ ℚ) (24 * (n : ℤ)) = 24 * (n : ℚ) := by simp
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, ha, hb]
  rwa [e] at this

theorem fib_period (k : ℕ) :
    Nat.fib (2 * (k + 72)) % 7429 = Nat.fib (2 * k) % 7429 ∧
      Nat.fib (2 * (k + 72) + 1) % 7429 = Nat.fib (2 * k + 1) % 7429 := by
  have h143 : Nat.fib 143 % 7429 = 1 := by norm_num [Nat.fib]
  have h144 : Nat.fib 144 % 7429 = 0 := by norm_num [Nat.fib]
  have e1 : Nat.fib (2 * (k + 72)) = Nat.fib (2 * k) * Nat.fib 143 + Nat.fib (2 * k + 1) * Nat.fib 144 := by
    rw [show 2 * (k + 72) = 2 * k + 143 + 1 by ring, Nat.fib_add (2 * k) 143]
  have e2 : Nat.fib (2 * (k + 72) + 1) =
      Nat.fib (2 * k + 1) * Nat.fib 143 + Nat.fib (2 * k + 1 + 1) * Nat.fib 144 := by
    rw [show 2 * (k + 72) + 1 = (2 * k + 1) + 143 + 1 by ring, Nat.fib_add (2 * k + 1) 143]
  constructor
  · rw [e1, Nat.add_mod, Nat.mul_mod, h143, Nat.mul_mod (Nat.fib (2 * k + 1)), h144]; simp
  · rw [e2, Nat.add_mod, Nat.mul_mod, h143, Nat.mul_mod (Nat.fib (2 * k + 1 + 1)), h144]; simp

theorem fib_period' (k : ℕ) :
    Nat.fib (2 * k) % 7429 = Nat.fib (2 * (k % 72)) % 7429 ∧
      Nat.fib (2 * k + 1) % 7429 = Nat.fib (2 * (k % 72) + 1) % 7429 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 72 with h | h
    · rw [Nat.mod_eq_of_lt h]; exact ⟨rfl, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 72 := ⟨k - 72, by omega⟩
      have := ih j (by omega)
      rw [(fib_period j).1, (fib_period j).2, Nat.add_mod_right]
      exact this

theorem lucas_mod (k : ℕ) :
    (Nat.fib (2 * k) + Nat.fib (2 * k + 2)) % 7429 =
      (Nat.fib (2 * (k % 72)) + Nat.fib (2 * (k % 72) + 2)) % 7429 := by
  rw [show Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) from Nat.fib_add_two,
    show Nat.fib (2 * (k % 72) + 2) = Nat.fib (2 * (k % 72)) + Nat.fib (2 * (k % 72) + 1)
      from Nat.fib_add_two]
  have := fib_period' k
  omega

theorem good17 : ∀ j ∈ ([1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16, 19, 20, 21, 23, 24, 25, 28, 29, 30, 32, 33, 34, 37, 38, 39, 41, 42, 43, 46, 47, 48, 50, 51, 52, 55, 56, 57, 59, 60, 61, 64, 65, 66, 68, 69, 70] : List ℕ),
    (∀ x : ℕ, x < 17 → ¬ ((17 : ℕ) : ℤ) ∣ (x : ℤ) ^ 5 - 10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) * (x : ℤ) ^ 2 - 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ)) ∧
    (∀ u : ℕ, u < 17 → ∀ v : ℕ, v < 17 →
      ¬ (((17 : ℕ) : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        ((17 : ℕ) : ℤ) ∣ (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ))) := by
  decide +kernel

theorem good19 : ∀ j ∈ ([0, 8, 9, 17, 18, 26, 27, 35, 36, 44, 45, 53, 54, 62, 63, 71] : List ℕ),
    (∀ x : ℕ, x < 19 → ¬ ((19 : ℕ) : ℤ) ∣ (x : ℤ) ^ 5 - 10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) * (x : ℤ) ^ 2 - 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ)) ∧
    (∀ u : ℕ, u < 19 → ∀ v : ℕ, v < 19 →
      ¬ (((19 : ℕ) : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        ((19 : ℕ) : ℤ) ∣ (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ))) := by
  decide +kernel

theorem good23 : ∀ j ∈ ([4, 13, 22, 31, 40, 49, 58, 67] : List ℕ),
    (∀ x : ℕ, x < 23 → ¬ ((23 : ℕ) : ℤ) ∣ (x : ℤ) ^ 5 - 10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) * (x : ℤ) ^ 2 - 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ)) ∧
    (∀ u : ℕ, u < 23 → ∀ v : ℕ, v < 23 →
      ¬ (((23 : ℕ) : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        ((23 : ℕ) : ℤ) ∣ (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ))) := by
  decide +kernel

theorem classes_cover : ∀ j : ℕ, j < 72 →
    j ∈ ([1, 2, 3, 5, 6, 7, 10, 11, 12, 14, 15, 16, 19, 20, 21, 23, 24, 25, 28, 29, 30, 32, 33, 34, 37, 38, 39, 41, 42, 43, 46, 47, 48, 50, 51, 52, 55, 56, 57, 59, 60, 61, 64, 65, 66, 68, 69, 70] : List ℕ) ∨ j ∈ ([0, 8, 9, 17, 18, 26, 27, 35, 36, 44, 45, 53, 54, 62, 63, 71] : List ℕ) ∨ j ∈ ([4, 13, 22, 31, 40, 49, 58, 67] : List ℕ) := by
  decide

/-- transfer irreducibility mod p from the residue class representative -/
theorem irr_of_class (p : ℕ) [Fact p.Prime] (hp : p ∣ 7429) (k j : ℕ)
    (hj : (Nat.fib (2 * k) + Nat.fib (2 * k + 2)) % 7429 = (Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429)
    (h1 : ∀ x : ℕ, x < p → ¬ (p : ℤ) ∣ (x : ℤ) ^ 5 - 10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) * (x : ℤ) ^ 2 - 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ))
    (h2 : ∀ u : ℕ, u < p → ∀ v : ℕ, v < p →
      ¬ ((p : ℤ) ∣ ((u : ℤ) ^ 2 - v) * v + (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * u ∧
        (p : ℤ) ∣ (-10 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) + 2 * u * v - (u : ℤ) ^ 3) * v + 24 * (((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ))) :
    Irreducible (X ^ 5 - C (10 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) * X ^ 2 -
      C (24 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) : ℚ[X]) := by
  apply irr_rat p
  have key := irr_mod p _ h1 h2
  have hc : ((((Nat.fib (2 * j) + Nat.fib (2 * j + 2)) % 7429 : ℕ) : ℤ) : ZMod p) =
      (((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℤ) : ZMod p) := by
    rw [← hj]
    simp only [Int.cast_natCast]
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq _ _).of_dvd hp
  rw [hc] at key
  exact key

theorem irreducible_lucas (k : ℕ) :
    Irreducible (X ^ 5 - C (10 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) * X ^ 2 -
      C (24 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) : ℚ[X]) := by
  have hj := lucas_mod k
  rcases classes_cover (k % 72) (Nat.mod_lt _ (by norm_num)) with h | h | h
  · have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    exact irr_of_class 17 (by norm_num) k (k % 72) hj (good17 _ h).1 (good17 _ h).2
  · have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    exact irr_of_class 19 (by norm_num) k (k % 72) hj (good19 _ h).1 (good19 _ h).2
  · have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    exact irr_of_class 23 (by norm_num) k (k % 72) hj (good23 _ h).1 (good23 _ h).2

end OMA.A135064H2

theorem OMA.solution : OMA.R_oeis_a135064_R1.H2 :=
  fun k _ => OMA.A135064H2.irreducible_lucas k

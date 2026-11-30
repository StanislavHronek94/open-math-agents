import OMAReductions.R_oeis_a135064_R2
import Mathlib

-- Step oeis-a135064.R2.H1: if 3 does not divide the order of the Galois group of
-- x^5 - 10 n x^2 - 24 n (n an odd-indexed Lucas number, n^2 + 4 = 5 m^2), then the sextic
-- t^6 - 6000 n^2 t^2 - 36000 n^2 m t - 10000 n^4 has a rational root.
-- Method: the Galois group acts on the five roots by even permutations (reduction file). Relabel the
-- roots so that an element of order 5 acts as i -> i+1. With no element of order 3, every group
-- element then acts as i -> h0 + i or i -> h0 - i (checked by `decide` on Perm (Fin 5)), so the
-- pentagonal sum theta = sum_i w_i w_(i+1) is fixed, hence rational. Finally theta satisfies
-- theta^6 - 25 e3 e5 theta^2 - delta theta - e3^4 = 0 whenever e1 = e2 = e4 = 0 (delta = product of
-- root differences); the cofactors of this identity were found by exact linear algebra (SymPy).
-- (The sextic itself was reported by @masmt555 in a site note; all Lean code is new.)

open Polynomial

namespace OMA.A135064R2H1

open OMA.R_oeis_a135064_R2


/-- The pentagonal resolvent identity for a quintic with e1 = e2 = e4 = 0. -/
theorem pent_id {R : Type*} [CommRing R] (a b c d e : R) (h1 : a + b + c + d + e = 0)
    (h2 : a*b+a*c+a*d+a*e+b*c+b*d+b*e+c*d+c*e+d*e = 0)
    (h4 : a*b*c*d+a*b*c*e+a*b*d*e+a*c*d*e+b*c*d*e = 0) :
    (a*b+b*c+c*d+d*e+e*a) ^ 6 - 25 * (a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e) * (a*b*c*d*e) * (a*b+b*c+c*d+d*e+e*a) ^ 2
      - ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) * (a*b+b*c+c*d+d*e+e*a)
      - (a*b*c+a*b*d+a*b*e+a*c*d+a*c*e+a*d*e+b*c*d+b*c*e+b*d*e+c*d*e) ^ 4 = 0 := by
  obtain rfl : e = -(a + b + c + d) := by linear_combination h1
  linear_combination
    (      - d^10 + c*d^9 - c^3*d^7 + 2*c^4*d^6 + 3*c^5*d^5 + c^6*d^4 - 5*b*d^9 + 11*b*c*d^8
      + b*c^2*d^7 + 66*b*c^3*d^6 + 172*b*c^4*d^5 + 162*b*c^5*d^4 + 59*b*c^6*d^3 - 5*b*c^7*d^2
      - 5*b*c^8*d - 9*b^2*d^8 + 24*b^2*c*d^7 - 68*b^2*c^2*d^6 + 79*b^2*c^3*d^5 + 202*b^2*c^4*d^4
      + 55*b^2*c^5*d^3 - 66*b^2*c^6*d^2 - 25*b^2*c^7*d - 6*b^3*d^7 + 53*b^3*c*d^6
      - 32*b^3*c^2*d^5 + 192*b^3*c^3*d^4 + 91*b^3*c^4*d^3 - 77*b^3*c^5*d^2 - 19*b^3*c^6*d
      + b^4*d^6 + 35*b^4*c*d^5 + 64*b^4*c^2*d^4 + 203*b^4*c^3*d^3 + 24*b^4*c^4*d^2
      + 50*b^4*c^5*d + b^4*c^6 + 3*b^5*d^5 + 28*b^5*c*d^4 + 92*b^5*c^2*d^3 + 95*b^5*c^3*d^2
      + 115*b^5*c^4*d + 3*b^5*c^5 + b^6*d^4 + 22*b^6*c*d^3 + 15*b^6*c^2*d^2 + 102*b^6*c^3*d
      + b^6*c^4 - 5*b^7*c*d^2 + 35*b^7*c^2*d + 5*b^8*c*d - 11*a*d^9 + 5*a*c*d^8 + 17*a*c^2*d^7
      + 70*a*c^3*d^6 + 162*a*c^4*d^5 + 158*a*c^5*d^4 + 59*a*c^6*d^3 - 5*a*c^7*d^2 - 5*a*c^8*d
      - 43*a*b*d^8 + 67*a*b*c*d^7 + 42*a*b*c^2*d^6 + 202*a*b*c^3*d^5 + 452*a*b*c^4*d^4
      + 302*a*b*c^5*d^3 + 21*a*b*c^6*d^2 - 30*a*b*c^7*d - 5*a*b*c^8 - 64*a*b^2*d^7
      + 185*a*b^2*c*d^6 + 58*a*b^2*c^2*d^5 + 379*a*b^2*c^3*d^4 + 452*a*b^2*c^4*d^3
      + 8*a*b^2*c^5*d^2 - 105*a*b^2*c^6*d - 25*a*b^2*c^7 - 3*a*b^3*d^6 + 225*a*b^3*c*d^5
      + 186*a*b^3*c^2*d^4 + 503*a*b^3*c^3*d^3 + 144*a*b^3*c^4*d^2 - 83*a*b^3*c^5*d
      - 23*a*b^3*c^6 + 35*a*b^4*d^5 + 153*a*b^4*c*d^4 + 368*a*b^4*c^2*d^3 + 313*a*b^4*c^3*d^2
      + 133*a*b^4*c^4*d + 40*a*b^4*c^5 + 42*a*b^5*d^4 + 141*a*b^5*c*d^3 + 225*a*b^5*c^2*d^2
      + 237*a*b^5*c^3*d + 125*a*b^5*c^4 + 26*a*b^6*d^3 + 35*a*b^6*c*d^2 + 135*a*b^6*c^2*d
      + 106*a*b^6*c^3 - 5*a*b^7*d^2 + 35*a*b^7*c*d + 35*a*b^7*c^2 + 5*a*b^8*d + 5*a*b^8*c
      - 54*a^2*d^8 - 8*a^2*c*d^7 + 20*a^2*c^2*d^6 + 2*a^2*c^3*d^5 + 42*a^2*c^4*d^4
      + 78*a^2*c^5*d^3 + 29*a^2*c^6*d^2 - 160*a^2*b*d^7 + 212*a^2*b*c*d^6 + 259*a^2*b*c^2*d^5
      + 180*a^2*b*c^3*d^4 + 277*a^2*b*c^4*d^3 + 162*a^2*b*c^5*d^2 + 20*a^2*b*c^6*d
      - 101*a^2*b^2*d^6 + 603*a^2*b^2*c*d^5 + 415*a^2*b^2*c^2*d^4 + 390*a^2*b^2*c^3*d^3
      + 296*a^2*b^2*c^4*d^2 + 60*a^2*b^2*c^5*d - 5*a^2*b^2*c^6 + 46*a^2*b^3*d^5
      + 426*a^2*b^3*c*d^4 + 389*a^2*b^3*c^2*d^3 + 383*a^2*b^3*c^3*d^2 + 88*a^2*b^3*c^4*d
      - 10*a^2*b^3*c^5 + 19*a^2*b^4*d^4 + 229*a^2*b^4*c*d^3 + 286*a^2*b^4*c^2*d^2
      + 114*a^2*b^4*c^3*d - 41*a^2*b^4*c^4 + 57*a^2*b^5*d^3 + 117*a^2*b^5*c*d^2
      + 73*a^2*b^5*c^2*d + 13*a^2*b^5*c^3 - a^2*b^6*d^2 + 26*a^2*b^6*c*d + 19*a^2*b^6*c^2
      + 5*a^2*b^7*d + 5*a^2*b^7*c - 155*a^3*d^7 - 70*a^3*c*d^6 + 87*a^3*c^2*d^5 + 25*a^3*c^3*d^4
      - 9*a^3*c^4*d^3 + 27*a^3*c^5*d^2 + 11*a^3*c^6*d - 298*a^3*b*d^6 + 492*a^3*b*c*d^5
      + 810*a^3*b*c^2*d^4 + 410*a^3*b*c^3*d^3 + 194*a^3*b*c^4*d^2 + 61*a^3*b*c^5*d + 7*a^3*b*c^6
      - 8*a^3*b^2*d^5 + 1014*a^3*b^2*c*d^4 + 756*a^3*b^2*c^2*d^3 + 399*a^3*b^2*c^3*d^2
      + 223*a^3*b^2*c^4*d + 52*a^3*b^2*c^5 + 77*a^3*b^3*d^4 + 440*a^3*b^3*c*d^3
      + 380*a^3*b^3*c^2*d^2 + 308*a^3*b^3*c^3*d + 108*a^3*b^3*c^4 + 36*a^3*b^4*d^3
      + 227*a^3*b^4*c*d^2 + 202*a^3*b^4*c^2*d + 11*a^3*b^4*c^3 + 33*a^3*b^5*d^2 + 52*a^3*b^5*c*d
      - 5*a^3*b^5*c^2 - a^3*b^6*d - a^3*b^6*c - 285*a^4*d^6 - 203*a^4*c*d^5 + 112*a^4*c^2*d^4
      + 117*a^4*c^3*d^3 + 44*a^4*c^4*d^2 + 17*a^4*c^5*d + a^4*c^6 - 321*a^4*b*d^5
      + 642*a^4*b*c*d^4 + 1019*a^4*b*c^2*d^3 + 471*a^4*b*c^3*d^2 + 98*a^4*b*c^4*d + 3*a^4*b*c^5
      + 92*a^4*b^2*d^4 + 815*a^4*b^2*c*d^3 + 465*a^4*b^2*c^2*d^2 + 131*a^4*b^2*c^3*d
      + 29*a^4*b^2*c^4 + 65*a^4*b^3*d^3 + 215*a^4*b^3*c*d^2 + 209*a^4*b^3*c^2*d
      + 147*a^4*b^3*c^3 + 42*a^4*b^4*d^2 + 122*a^4*b^4*c*d + 77*a^4*b^4*c^2 + 13*a^4*b^5*d
      + 17*a^4*b^5*c + a^4*b^6 - 348*a^5*d^5 - 326*a^5*c*d^4 - 23*a^5*c^2*d^3 + 46*a^5*c^3*d^2
      + 20*a^5*c^4*d + 3*a^5*c^5 - 208*a^5*b*d^4 + 482*a^5*b*c*d^3 + 618*a^5*b*c^2*d^2
      + 215*a^5*b*c^3*d + 20*a^5*b*c^4 + 92*a^5*b^2*d^3 + 294*a^5*b^2*c*d^2 + 33*a^5*b^2*c^2*d
      - 37*a^5*b^2*c^3 + 22*a^5*b^3*d^2 + 32*a^5*b^3*c*d + 44*a^5*b^3*c^2 + 17*a^5*b^4*d
      + 27*a^5*b^4*c + 3*a^5*b^5 - 285*a^6*d^4 - 298*a^6*c*d^3 - 101*a^6*c^2*d^2 - 13*a^6*c^3*d
      + a^6*c^4 - 70*a^6*b*d^3 + 232*a^6*b*c*d^2 + 205*a^6*b*c^2*d + 43*a^6*b*c^3
      + 40*a^6*b^2*d^2 + 22*a^6*b^2*c*d - 38*a^6*b^2*c^2 - 4*a^6*b^3*c + 2*a^6*b^4 - 155*a^7*d^3
      - 155*a^7*c*d^2 - 54*a^7*c^2*d - 6*a^7*c^3 - 3*a^7*b*d^2 + 72*a^7*b*c*d + 34*a^7*b*c^2
      + 7*a^7*b^2*d - 9*a^7*b^2*c - a^7*b^3 - 54*a^8*d^2 - 43*a^8*c*d - 9*a^8*c^2 + 5*a^8*b*d
      + 11*a^8*b*c - 11*a^9*d - 5*a^9*c + a^9*b - a^10) * h2 +
    (      - 10*c*d^7 - 70*c^2*d^6 - 155*c^3*d^5 - 205*c^4*d^4 - 145*c^5*d^3 - 50*c^6*d^2 + 5*c^7*d
      + 5*c^8 + 10*b*d^7 + 30*b*c*d^6 - 35*b*c^2*d^5 - 155*b*c^3*d^4 - 150*b*c^4*d^3
      - 10*b*c^5*d^2 + 75*b*c^6*d + 25*b*c^7 - 10*b^2*d^6 - 5*b^2*c*d^5 - 95*b^2*c^2*d^4
      - 185*b^2*c^3*d^3 - 30*b^2*c^4*d^2 + 125*b^2*c^5*d + 30*b^2*c^6 - 5*b^3*d^5 - 25*b^3*c*d^4
      - 110*b^3*c^2*d^3 - 150*b^3*c^3*d^2 + 80*b^3*c^4*d - 10*b^3*c^5 - 45*b^4*d^4
      - 50*b^4*c*d^3 - 185*b^4*c^2*d^2 - 50*b^4*c^3*d - 95*b^4*c^4 - 10*b^5*d^3 - 75*b^5*c*d^2
      - 80*b^5*c^2*d - 135*b^5*c^3 - 25*b^6*d^2 - 10*b^6*c*d - 105*b^6*c^2 + 5*b^7*d - 35*b^7*c
      - 5*b^8 + 5*a*d^7 + 20*a*c*d^6 + 15*a*c^2*d^5 - 35*a*c^3*d^4 - 75*a*c^4*d^3 - 60*a*c^5*d^2
      - 20*a*c^6*d + 20*a*b*c*d^5 + 10*a*b*c^2*d^4 - 80*a*b*c^3*d^3 - 75*a*b*c^4*d^2
      + 20*a*b*c^6 + 15*a*b^2*d^5 + 35*a*b^2*c*d^4 + 45*a*b^2*c^2*d^3 + 75*a*b^2*c^4*d
      + 60*a*b^2*c^5 - 10*a*b^3*d^4 - 45*a*b^3*c^2*d^2 + 80*a*b^3*c^3*d + 75*a*b^3*c^4
      + 10*a*b^4*d^3 - 35*a*b^4*c*d^2 - 10*a*b^4*c^2*d + 35*a*b^4*c^3 - 15*a*b^5*d^2
      - 20*a*b^5*c*d - 15*a*b^5*c^2 - 20*a*b^6*c - 5*a*b^7) * h4


theorem d5_dec : ∀ h : Equiv.Perm (Fin 5), Equiv.Perm.sign h = 1 →
    (∀ j : Fin 5, ((finRotate 5) ^ (j : ℕ) * h) ^ 3 = 1 → (finRotate 5) ^ (j : ℕ) * h = 1) →
    (∀ i, h i = h 0 + i) ∨ (∀ i, h i = h 0 - i) := by
  decide +kernel

theorem conj_dec : ∀ c : Equiv.Perm (Fin 5), c ^ 5 = 1 → c ≠ 1 →
    ∃ P : Equiv.Perm (Fin 5), P⁻¹ * c * P = finRotate 5 := by
  decide +kernel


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

end OMA.A135064R2H1

theorem OMA.solution : OMA.R_oeis_a135064_R2.H1 :=
  fun k _ h3 => OMA.A135064R2H1.resolvent_root _ (Nat.fib (2 * k + 1))
    (Nat.add_pos_right _ (Nat.fib_pos.mpr (by omega)))
    (OMA.R_oeis_a135064_R2.lucas_pell k) (OMA.R_oeis_a135064_R2.irreducible_lucas k) h3

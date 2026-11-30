import OMAStatements.S_oeis_a135064

/-!
# Reduction of OEIS A135064 (Galois group A_5 of x^5 - 10 n x^2 - 24 n and the Lucas bisection)

Proved here, with no extra assumption:
* an A_5 Galois group forces the discriminant 7200^2 n^4 * 5 (n^2 + 4) to be a rational square,
  hence n^2 + 4 = 5 m^2 (the Galois group fixes the product of the root differences, because A_5
  has no subgroup of index 2);
* n^2 + 4 = 5 m^2 exactly when n = fib (2k) + fib (2k+2) (descent);
* conversely, when n^2 + 4 = 5 m^2, the Galois group acts on the five roots by even permutations
  (Vandermonde determinant), and an irreducible quintic whose Galois group has order divisible by 3
  then has Galois group A_5 (a subgroup of A_5 of order divisible by 15 is A_5).

Left as hypotheses: the three arithmetic facts about the family (Wong, Proc. AMS 145 (2017)).
-/

open Polynomial

namespace OMA.R_oeis_a135064_R1

/-- For n = 4 the quintic x^5 - 40 x^2 - 96 does not have Galois group A_5 (it is D_5). -/
def H1 : Prop :=
  ¬ Nonempty ((Polynomial.X ^ 5 - Polynomial.C (10 * ((4 : ℕ) : ℚ)) * Polynomial.X ^ 2 -
    Polynomial.C (24 * ((4 : ℕ) : ℚ)) : Polynomial ℚ).Gal ≃* alternatingGroup (Fin 5))

/-- The quintic is irreducible at every odd-indexed Lucas number other than 4. -/
def H2 : Prop :=
  ∀ k : ℕ, k ≠ 1 → Irreducible
    (Polynomial.X ^ 5 - Polynomial.C (10 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) *
      Polynomial.X ^ 2 -
      Polynomial.C (24 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) : Polynomial ℚ)

/-- At every odd-indexed Lucas number other than 4, the order of the Galois group is divisible by 3. -/
def H3 : Prop :=
  ∀ k : ℕ, k ≠ 1 → 3 ∣ Nat.card
    (Polynomial.X ^ 5 - Polynomial.C (10 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) *
      Polynomial.X ^ 2 -
      Polynomial.C (24 * ((Nat.fib (2 * k) + Nat.fib (2 * k + 2) : ℕ) : ℚ)) : Polynomial ℚ).Gal


theorem sign_id0 {R : Type*} [CommRing R] (a01 a02 a03 a04 a12 a13 a14 a23 a24 a34 : R) :
    (a01 * a02 * a03 * a04 * a12 * a13 * a14 * a23 * a24 * a34) ^ 2 =
      (a01 * a02 * a03 * a04) * ((-a01) * a12 * a13 * a14) *
        ((-a02) * (-a12) * a23 * a24) * ((-a03) * (-a13) * (-a23) * a34) *
        ((-a04) * (-a14) * (-a24) * (-a34)) := by
  ring

theorem sign_id {R : Type*} [CommRing R] (a b c d e : R) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      ((a-b)*(a-c)*(a-d)*(a-e)) * ((b-a)*(b-c)*(b-d)*(b-e)) * ((c-a)*(c-b)*(c-d)*(c-e)) *
        ((d-a)*(d-b)*(d-c)*(d-e)) * ((e-a)*(e-b)*(e-c)*(e-d)) := by
  have := sign_id0 (a-b) (a-c) (a-d) (a-e) (b-c) (b-d) (b-e) (c-d) (c-e) (d-e)
  simp only [neg_sub] at this
  exact this

theorem reorder5 {R : Type*} [CommRing R] (x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : R) :
    x1 * y1 * (x2 * y2) * (x3 * y3) * (x4 * y4) * (x5 * y5) = (x1 * x2 * x3 * x4 * x5) * (y1 * y2 * y3 * y4 * y5) := by
  ring

theorem reorder5' {R : Type*} [CommRing R] (g1 g2 g3 g4 g5 a b c d e : R) :
    g1 * g2 * g3 * g4 * g5 * (a * b * c * d * e) = (g1 * a) * (g2 * b) * (g3 * c) * (g4 * d) * (g5 * e) := by
  ring

theorem reorder5'' {R : Type*} [CommRing R] (k a b c d e : R) :
    (k * a) * (k * b) * (k * c) * (k * d) * (k * e) = k ^ 5 * (a * b * c * d * e) := by
  ring

/-- derivative at a root -/
theorem deriv_root {K : Type*} [Field K] (n r a b c d : K)
    (hP : (X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) : K[X]) =
      (X - C r) * ((X - C a) * (X - C b) * (X - C c) * (X - C d))) :
    (r - a) * (r - b) * (r - c) * (r - d) = 5 * r ^ 4 - 20 * n * r := by
  have h := congrArg (fun q : K[X] => (derivative q).eval r) hP
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_X_pow,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow, sub_self, zero_mul,
    sub_zero, one_mul, mul_one, zero_add, add_zero] at h
  simp at h
  linear_combination -h

theorem disc_sq {K : Type*} [Field K] [CharZero K] (n : K) (hn : n ≠ 0) (I : K) (hI : I ^ 2 = -4) (a b c d e : K)
    (hP : (X ^ 5 - C (10 * n) * X ^ 2 - C (24 * n) : K[X]) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d) * (X - C e)) :
    ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 =
      259200000 * n ^ 4 * (n ^ 2 + 4) := by
  have ev : ∀ t : K, t ^ 5 - 10 * n * t ^ 2 - 24 * n = (t - a) * (t - b) * (t - c) * (t - d) * (t - e) := by
    intro t
    have := congrArg (fun q : K[X] => q.eval t) hP
    simpa using this
  have ha := deriv_root n a b c d e (by rw [hP]; ring)
  have hb := deriv_root n b a c d e (by rw [hP]; ring)
  have hc := deriv_root n c a b d e (by rw [hP]; ring)
  have hd := deriv_root n d a b c e (by rw [hP]; ring)
  have he := deriv_root n e a b c d (by rw [hP]; ring)
  have ra := ev a; have rb := ev b; have rc := ev c; have rd := ev d; have re := ev e
  simp only [sub_self, zero_mul, mul_zero] at ra rb rc rd re
  have h0 := ev 0
  have hI1 := ev I
  have hI2 := ev (-I)
  have hprod : a * b * c * d * e = 24 * n := by linear_combination h0
  have hsq : (a^2+4)*(b^2+4)*(c^2+4)*(d^2+4)*(e^2+4) = 256 * (n^2+4) := by
    have e1 : ∀ r : K, r ^ 2 + 4 = (I - r) * (-I - r) := by intro r; linear_combination hI
    rw [e1 a, e1 b, e1 c, e1 d, e1 e]
    have I5 : I ^ 5 = 16 * I := by linear_combination (I^3 - 4 * I) * hI
    have : (I - a) * (-I - a) * ((I - b) * (-I - b)) * ((I - c) * (-I - c)) * ((I - d) * (-I - d)) * ((I - e) * (-I - e))
       = (I ^ 5 - 10 * n * I ^ 2 - 24 * n) * ((-I) ^ 5 - 10 * n * (-I) ^ 2 - 24 * n) := by
      rw [hI1, hI2]; exact reorder5 _ _ _ _ _ _ _ _ _ _
    rw [this]
    linear_combination (n^2*10*(10*I^2+8) - (I^8-4*I^6+16*I^4-64*I^2+256)) * hI
  have key : ((a-b)*(a-c)*(a-d)*(a-e)*(b-c)*(b-d)*(b-e)*(c-d)*(c-e)*(d-e)) ^ 2 * (24 * n) =
      259200000 * n ^ 4 * (n ^ 2 + 4) * (24 * n) := by
    rw [sign_id, ← hprod]
    have fa : (a-b)*(a-c)*(a-d)*(a-e) * a = 30 * n * (a^2+4) := by rw [ha]; linear_combination 5 * ra
    have fb : (b-a)*(b-c)*(b-d)*(b-e) * b = 30 * n * (b^2+4) := by rw [hb]; linear_combination 5 * rb
    have fc : (c-a)*(c-b)*(c-d)*(c-e) * c = 30 * n * (c^2+4) := by rw [hc]; linear_combination 5 * rc
    have fd : (d-a)*(d-b)*(d-c)*(d-e) * d = 30 * n * (d^2+4) := by rw [hd]; linear_combination 5 * rd
    have fe : (e-a)*(e-b)*(e-c)*(e-d) * e = 30 * n * (e^2+4) := by rw [he]; linear_combination 5 * re
    rw [reorder5' _ _ _ _ _ a b c d e, fa, fb, fc, fd, fe, reorder5'' (30 * n), hsq, hprod]
    ring
  exact mul_right_cancel₀ (mul_ne_zero (by norm_num) hn) key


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
/-- An A5 Galois group forces the Pell condition n^2 + 4 = 5 m^2. -/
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


theorem fib_even_step (k : ℕ) :
    Nat.fib (2 * (k + 1)) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) ∧
      Nat.fib (2 * (k + 1) + 1) = Nat.fib (2 * k) + 2 * Nat.fib (2 * k + 1) := by
  have e1 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
  have e2 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
  refine ⟨e1, ?_⟩
  rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, e2, e1]; ring

theorem fib_pair (k : ℕ) :
    Nat.fib (2 * k) ^ 2 + Nat.fib (2 * k) * Nat.fib (2 * k + 1) + 1 = Nat.fib (2 * k + 1) ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨e1, e2⟩ := fib_even_step k
    rw [e1, e2]
    nlinarith [ih]

theorem pair_descent : ∀ a b : ℕ, a ^ 2 + a * b + 1 = b ^ 2 →
    ∃ k, a = Nat.fib (2 * k) ∧ b = Nat.fib (2 * k + 1) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · refine ⟨0, rfl, ?_⟩
      have : b ^ 2 = 1 := by simpa using h.symm
      simpa using this
    · have hab : a < b := by
        by_contra! hba
        nlinarith [Nat.mul_le_mul hba hba]
      have hb2 : b ≤ 2 * a := by
        by_contra! hba
        obtain ⟨t, rfl⟩ : ∃ t, b = 2 * a + 1 + t := ⟨b - (2 * a + 1), by omega⟩
        nlinarith [h, Nat.zero_le (a * t), Nat.zero_le (t ^ 2), ha]
      obtain ⟨c, hc⟩ : ∃ c, 2 * a = b + c := ⟨2 * a - b, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
      have hca : c < a := by omega
      have hac : a = c + d := by omega
      have hprev : c ^ 2 + c * d + 1 = d ^ 2 := by
        subst hac
        have hb : b = c + 2 * d := by omega
        subst hb
        nlinarith [h]
      obtain ⟨k, hk1, hk2⟩ := ih c hca d hprev
      obtain ⟨e1, e2⟩ := fib_even_step k
      exact ⟨k + 1, by rw [e1, ← hk1, ← hk2]; omega, by rw [e2, ← hk1, ← hk2]; omega⟩

theorem lucas_pell (k : ℕ) :
    (Nat.fib (2 * k) + Nat.fib (2 * k + 2)) ^ 2 + 4 = 5 * Nat.fib (2 * k + 1) ^ 2 := by
  rw [show Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) from Nat.fib_add_two]
  nlinarith [fib_pair k]

theorem pell_lucas (n m : ℕ) (h : n ^ 2 + 4 = 5 * m ^ 2) :
    ∃ k, n = Nat.fib (2 * k) + Nat.fib (2 * k + 2) := by
  have hmn : m ≤ n := by
    by_contra! hnm
    nlinarith [Nat.mul_le_mul (show n + 1 ≤ m by omega) (show n + 1 ≤ m by omega)]
  have hpar : n % 2 = m % 2 := by
    have he : Even (n ^ 2 + 4) ↔ Even (5 * m ^ 2) := by rw [h]
    rw [Nat.even_add, Nat.even_pow' two_ne_zero, Nat.even_mul, Nat.even_pow' two_ne_zero] at he
    have h4 : Even 4 := by decide
    have h5 : ¬ Even 5 := by decide
    simp only [h4, h5, iff_true, false_or] at he
    rw [Nat.even_iff, Nat.even_iff] at he
    omega
  obtain ⟨a, ha⟩ : ∃ a, n = 2 * a + m := ⟨(n - m) / 2, by omega⟩
  subst ha
  obtain ⟨k, hk1, hk2⟩ := pair_descent a m (by nlinarith [h])
  refine ⟨k, ?_⟩
  rw [show Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) from Nat.fib_add_two,
    ← hk1, ← hk2]
  ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a135064.main := by
  intro h1 h2 h3 n hn
  constructor
  · intro hA
    obtain ⟨m, hm⟩ := gal_imp_sq n hn hA
    obtain ⟨k, hk⟩ := pell_lucas n m hm
    refine ⟨k, ?_, hk⟩
    rintro rfl
    have h4 : n = 4 := by rw [hk]; rfl
    subst h4
    exact h1 hA
  · rintro ⟨k, hk1, rfl⟩
    exact lucas_gal _ (Nat.fib (2 * k + 1)) hn (lucas_pell k) (h2 k hk1) (h3 k hk1)

end OMA.R_oeis_a135064_R1

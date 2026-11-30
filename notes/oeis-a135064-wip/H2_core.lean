import Mathlib

namespace OMA.A135064H2

theorem cop_of_primes (x y : ℤ) (hx : x ≠ 0) (h : ∀ p : ℤ, Prime p → p ∣ x → ¬ p ∣ y) :
    IsCoprime x y :=
  isCoprime_of_prime_dvd (fun h0 => hx h0.1) h

theorem unit_of_primes (e : ℤ) (he : e ≠ 0) (h : ∀ p : ℤ, Prime p → ¬ p ∣ e) : e = 1 ∨ e = -1 := by
  have : IsCoprime e e := cop_of_primes e e he (fun p hp hpe _ => h p hp hpe)
  exact Int.isUnit_iff.mp (isCoprime_self.mp this)


/-- Steps 2–3: normalisation. -/
theorem normal (a m b : ℤ) (ha : 0 < a) (hm : 4 * a ^ 2 + 1 = 5 * m ^ 2)
    (hE : a ^ 4 + 15 * a ^ 2 * b ^ 2 + 9 * a ^ 2 * b * m = 25 * b ^ 6) :
    ∃ x a1 C : ℤ, 0 < x ∧ 0 < a1 ∧ 0 < C ∧ a = x * a1 ∧ a1 * C = x ^ 4 ∧
      5 * (25 * C ^ 2 - a1 ^ 2 - 15 * x ^ 2) ^ 2 = 81 * (4 * x ^ 2 * a1 ^ 2 + 1) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : a ^ 4 = 0 := by linear_combination hE
    exact ha0 (pow_eq_zero_iff (by norm_num) |>.mp this)
  have cam : IsCoprime a m := ⟨-4 * a, 5 * m, by linear_combination -hm⟩
  have ca5 : IsCoprime a 5 := ⟨-4 * a, m ^ 2, by linear_combination -hm⟩
  have ca3 : IsCoprime a 3 := by
    refine cop_of_primes a 3 ha0 ?_
    intro p hp hpa hp3
    have h3a : (3 : ℤ) ∣ a := by
      have hp3' : Associated p 3 :=
        (hp.associated_of_dvd Int.prime_three hp3)
      exact hp3'.symm.dvd.trans hpa
    have h := congrArg (Int.cast : ℤ → ZMod 3) hm
    push_cast at h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mpr h3a] at h
    generalize (m : ZMod 3) = M at h
    revert M; decide
  have ca9m : IsCoprime a (9 * m) := by
    have : IsCoprime a (3 ^ 2) := ca3.pow_right
    exact (by norm_num at this; exact this : IsCoprime a 9).mul_right cam
  have ca25 : IsCoprime a 25 := by
    have : IsCoprime a (5 ^ 2) := ca5.pow_right
    norm_num at this; exact this
  -- a ∣ b^3
  have hdiv : a ∣ b ^ 3 := by
    have h1 : a ^ 2 ∣ 25 * (b ^ 3) ^ 2 :=
      ⟨a ^ 2 + 15 * b ^ 2 + 9 * b * m, by linear_combination -hE⟩
    have h2 : a ^ 2 ∣ (b ^ 3) ^ 2 := (ca25.pow_left).dvd_of_dvd_mul_left h1
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp h2
  obtain ⟨c, hc⟩ := hdiv
  have hE2 : a ^ 2 + 15 * b ^ 2 + 9 * b * m = 25 * c ^ 2 := by
    have : a ^ 2 * (a ^ 2 + 15 * b ^ 2 + 9 * b * m) = a ^ 2 * (25 * c ^ 2) := by
      have h6 : b ^ 6 = (b ^ 3) ^ 2 := by ring
      rw [h6, hc] at hE
      linear_combination hE
    exact mul_left_cancel₀ (pow_ne_zero 2 ha0) this
  obtain ⟨g, a1, c1, hg, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left c ha0)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hcop' : IsCoprime a1 c1 := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have key : (g : ℤ) ^ 2 * (25 * c1 ^ 2 - a1 ^ 2) = b * (15 * b + 9 * m) := by
    linear_combination -hE2
  have cg : IsCoprime (g : ℤ) (15 * b + 9 * m) := by
    refine cop_of_primes _ _ hg0 ?_
    intro p hp hpg hpw
    have hpa : p ∣ a1 * g := hpg.trans (dvd_mul_left _ _)
    have hpb : p ∣ b := hp.dvd_of_dvd_pow (n := 3) (by rw [hc]; exact hpa.mul_right _)
    have hp9 : p ∣ 9 * m := by
      have := dvd_sub hpw (hpb.mul_left 15)
      simpa using this
    exact hp.not_isUnit (ca9m.isUnit_of_dvd' hpa hp9)
  obtain ⟨e, rfl⟩ : (g : ℤ) ^ 2 ∣ b := (cg.pow_left).dvd_of_dvd_mul_right ⟨_, key.symm⟩
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg0
  have he1 : a1 * c1 = (g : ℤ) ^ 4 * e ^ 3 := by
    have : (g : ℤ) ^ 2 * (a1 * c1) = (g : ℤ) ^ 2 * ((g : ℤ) ^ 4 * e ^ 3) := by
      linear_combination -hc
    exact mul_left_cancel₀ hg2 this
  have he2 : 25 * c1 ^ 2 - a1 ^ 2 = e * (15 * (g : ℤ) ^ 2 * e + 9 * m) := by
    have : (g : ℤ) ^ 2 * (25 * c1 ^ 2 - a1 ^ 2) = (g : ℤ) ^ 2 * (e * (15 * (g : ℤ) ^ 2 * e + 9 * m)) := by
      linear_combination key
    exact mul_left_cancel₀ hg2 this
  have he0 : e ≠ 0 := by rintro rfl; simp at hb0
  have hu : e = 1 ∨ e = -1 := by
    refine unit_of_primes e he0 ?_
    intro p hp hpe
    have hpac : p ∣ a1 * c1 := by rw [he1]; exact hpe.pow (by norm_num) |>.mul_left _
    have hpd : p ∣ 25 * c1 ^ 2 - a1 ^ 2 := by rw [he2]; exact hpe.mul_right _
    rcases hp.dvd_or_dvd hpac with h | h
    · have : p ∣ 25 * c1 ^ 2 := by
        have := dvd_add hpd (h.pow (n := 2) (by norm_num)); simpa using this
      rcases hp.dvd_or_dvd this with h' | h'
      · exact hp.not_isUnit (ca25.isUnit_of_dvd' (h.mul_right _) h')
      · exact hp.not_isUnit (hcop'.isUnit_of_dvd' h (hp.dvd_of_dvd_pow h'))
    · have : p ∣ a1 ^ 2 := by
        have := dvd_sub (h.pow (n := 2) (by norm_num) |>.mul_left 25) hpd; simpa using this
      exact hp.not_isUnit (hcop'.isUnit_of_dvd' (hp.dvd_of_dvd_pow this) h)
  have hgpos : (0 : ℤ) < g := by exact_mod_cast hg
  have ha1 : 0 < a1 := pos_of_mul_pos_left ha hgpos.le
  rcases hu with rfl | rfl
  · refine ⟨g, a1, c1, hgpos, ha1, ?_, by ring, by linear_combination he1, ?_⟩
    · have : 0 < a1 * c1 := by rw [he1]; positivity
      exact pos_of_mul_pos_right this ha1.le
    · linear_combination (25 * c1 ^ 2 - a1 ^ 2 - 15 * (g:ℤ) ^ 2 + 9 * m) * 5 * he2 - 81 * hm
  · refine ⟨g, a1, -c1, hgpos, ha1, ?_, by ring, by linear_combination -he1, ?_⟩
    · have : 0 < a1 * -c1 := by rw [mul_neg, he1]; ring_nf; positivity
      exact pos_of_mul_pos_right this ha1.le
    · linear_combination (25 * c1 ^ 2 - a1 ^ 2 - 15 * (g:ℤ) ^ 2 - 9 * m) * 5 * he2 - 81 * hm

end OMA.A135064H2

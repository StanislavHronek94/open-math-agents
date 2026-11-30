import OMAReductions.R_oeis_a135064_R2
import Mathlib

-- Step oeis-a135064.R2.H2: for n = fib(2k) + fib(2k+2), m = fib(2k+1), k ≠ 1, the sextic
-- t^6 - 6000 n^2 t^2 - 36000 n^2 m t - 10000 n^4 has no rational root.
-- The theorem (Gal(x^5 - 10 n x^2 - 24 n) = A5 exactly at the odd-indexed Lucas numbers other than 4) is
-- Siman Wong, Proc. AMS 145 (2017) 5179-5190. The route below follows the plan in site notes by masmt555
-- (#436423, #438132, #442122, #443703: the sextic, the descent to n = 4a and the final trapping of
-- 125 d^2 between (45x -+ 3)^2 + 241 and + 245) and hkvst (#436861, #442864). No Lean code was copied.
-- 1. A rational root is an integer z; 10 | z, z = 10 s; parity gives n = 4a, m = 2m', s = 2b and
--    a^4 + 15 a^2 b^2 + 9 a^2 b m' = 25 b^6 with 4 a^2 + 1 = 5 m'^2.
-- 2. a | b^3, b^3 = a c; with g = gcd(a, c), a = g a1, c = g c1: g^2 | b (g is prime to 15 b + 9 m'),
--    b = g^2 e, and e = 1 or -1 (a prime factor of e would divide both a1 and c1).
-- 3. With x = g, C = e c1: a1 C = x^4 and 5 (25 C^2 - a1^2 - 15 x^2)^2 = 81 (4 x^2 a1^2 + 1), so
--    H(x, a1 - 5C) = 0 for an explicit polynomial H (cofactors found with SymPy).
-- 4. H(x, d) /= 0 for x >= 2: for x >= 64, three regions in W = 125 d^2 (polynomial identities in
--    t = x - 64 with sign-definite coefficients, and W - (45x -+ 3)^2 = 1 mod 5); for 2 <= x <= 63 a
--    bound |d| < 5x + 5 and a finite check by decide. So x = 1, a = 1, n = 4, k = 1.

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

/-- H(x,d) = Q² − 144x⁴d²(d²+20x⁴) -/
def Hf (x d : ℤ) : ℤ :=
  (5 * d ^ 4 + 100 * x ^ 4 * d ^ 2 - 162 * x ^ 2 * d ^ 2 - 1620 * x ^ 6 + 1125 * x ^ 4 - 81) ^ 2 -
    144 * x ^ 4 * d ^ 2 * (d ^ 2 + 20 * x ^ 4)

/-- 125⁴ · H as a quartic in W = 125 d². -/
def G (x W : ℤ) : ℤ :=
  25 * W ^ 4 + 125 * (1000 * x ^ 4 - 1620 * x ^ 2) * W ^ 3 +
    125 ^ 2 * (10000 * x ^ 8 - 48600 * x ^ 6 + 37350 * x ^ 4 - 810) * W ^ 2 +
    125 ^ 3 * (-324000 * x ^ 10 + 747000 * x ^ 8 - 364500 * x ^ 6 - 16200 * x ^ 4 + 26244 * x ^ 2) * W +
    125 ^ 4 * (2624400 * x ^ 12 - 3645000 * x ^ 10 + 1265625 * x ^ 8 + 262440 * x ^ 6 - 182250 * x ^ 4 + 6561)

theorem HG (x d : ℤ) : 125 ^ 4 * Hf x d = G x (125 * d ^ 2) := by
  unfold Hf G; ring

theorem r1abs (A0 A1 A2 A3 A4 U e : ℤ) (h0 : 0 < A0) (h1 : 0 ≤ A1) (h3 : 0 ≤ A3) (h4 : 0 ≤ A4)
    (he : 0 ≤ e) (heU : e ≤ U) (hB : 0 ≤ A2 - A3 * U) :
    0 < A0 + A1 * e + A2 * e ^ 2 - A3 * e ^ 3 + A4 * e ^ 4 := by
  have hA : 0 ≤ A2 - A3 * e := by nlinarith [mul_le_mul_of_nonneg_left heU h3]
  have k1 := mul_nonneg (sq_nonneg e) hA
  have k2 := mul_nonneg h1 he
  have k3 := mul_nonneg h4 (pow_nonneg he 4)
  have : A0 + A1 * e + A2 * e ^ 2 - A3 * e ^ 3 + A4 * e ^ 4 =
      A0 + A1 * e + e ^ 2 * (A2 - A3 * e) + A4 * e ^ 4 := by ring
  rw [this]; linarith

theorem chord (B0 B1 B2 B3 B4 L e : ℤ) (hL : 0 < L) (he : 0 ≤ e) (heL : e ≤ L) (hB0 : 0 < B0)
    (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (hB4 : 0 ≤ B4)
    (hfL : -B0 - B1 * L + B2 * L ^ 2 + B3 * L ^ 3 + B4 * L ^ 4 < 0) :
    -B0 - B1 * e + B2 * e ^ 2 + B3 * e ^ 3 + B4 * e ^ 4 < 0 := by
  set f0 := -B0
  set fL := -B0 - B1 * L + B2 * L ^ 2 + B3 * L ^ 3 + B4 * L ^ 4
  have hid : L * (-B0 - B1 * e + B2 * e ^ 2 + B3 * e ^ 3 + B4 * e ^ 4) =
      (L - e) * f0 + e * fL - e * L * (L - e) * (B2 + B3 * (L + e) + B4 * (L ^ 2 + L * e + e ^ 2)) := by
    simp only [f0, fL]; ring
  have hK : 0 ≤ e * L * (L - e) * (B2 + B3 * (L + e) + B4 * (L ^ 2 + L * e + e ^ 2)) := by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg he hL.le) (by linarith)
    · have : 0 ≤ L + e := by linarith
      positivity
  have h1 : (L - e) * f0 ≤ (L - e) * (-1) := mul_le_mul_of_nonneg_left (by simp only [f0]; linarith) (by linarith)
  have h2 : e * fL ≤ e * (-1) := mul_le_mul_of_nonneg_left (by linarith) he
  have : L * (-B0 - B1 * e + B2 * e ^ 2 + B3 * e ^ 3 + B4 * e ^ 4) < 0 := by
    rw [hid]; nlinarith
  exact neg_of_mul_neg_right this hL.le

-- generated by gen.py
theorem r1 (t e : ℤ) (ht : 0 ≤ t) (he : 0 ≤ e) (heU : e ≤ 2025*t^2 + 258930*t + 8277370) :
    0 < G (64 + t) (2025*t^2 + 258930*t + 8277370 - e) := by
  have hid : G (64 + t) (2025*t^2 + 258930*t + 8277370 - e) = (168750000000*t^9 + 86607343750000*t^8 + 19459760000000000*t^7 + 2501042899900000000*t^6 + 201225557788943750000*t^5 + 10390506715816985250000*t^4 + 337179125518352149000000*t^3 + 6336907968670871900875000*t^2 + 54809263371233026222750000*t + 58524313948824812111265625) + (84375000000*t^9 + 48600625000000*t^8 + 12441920000000000*t^7 + 1858017261775000000*t^6 + 178371945675215000000*t^5 + 11415950660636753125000*t^4 + 487086778161756368300000*t^3 + 13360264370558606046100000*t^2 + 213766936103512201658525000*t + 1520139580181714686680825000) * e + (156250000*t^8 + 80000000000*t^7 + 17920000000000*t^6 + 2293759898750000*t^5 + 183500767662250000*t^4 + 9395236828736000000*t^3 + 300647446829066935000*t^2 + 5497549710689635430000*t + 43980357439105506478750) * e ^ 2 - (125000*t^4 + 32000000*t^3 + 3072000000*t^2 + 131071973000*t + 2097150297000) * e ^ 3 + 25 * e ^ 4 := by
    unfold G; ring
  have hB : (156250000*t^8 + 80000000000*t^7 + 17920000000000*t^6 + 2293759898750000*t^5 + 183500767662250000*t^4 + 9395236828736000000*t^3 + 300647446829066935000*t^2 + 5497549710689635430000*t + 43980357439105506478750) - (125000*t^4 + 32000000*t^3 + 3072000000*t^2 + 131071973000*t + 2097150297000) * (2025*t^2 + 258930*t + 8277370) = 156250000*t^8 + 80000000000*t^7 + 17919746875000*t^6 + 2293662732500000*t^5 + 183485226431000000*t^4 + 9393911099190675000*t^3 + 300583833553106620000*t^2 + 5495921764346082210000*t + 43962998550151627588750 := by ring
  rw [hid]; exact r1abs _ _ _ _ _ _ e (by positivity) (by positivity) (by positivity) (by norm_num) he heU (by rw [hB]; positivity)
theorem r2 (t e : ℤ) (ht : 0 ≤ t) (he : 0 ≤ e) (heL : e ≤ 540*t + 34555) :
    G (64 + t) (2025*t^2 + 258930*t + 8277375 + e) < 0 := by
  have hid : G (64 + t) (2025*t^2 + 258930*t + 8277375 + e) = -(253125000000*t^9 + 156391875000000*t^8 + 42747840000000000*t^7 + 6788595408975000000*t^6 + 690576826589662500000*t^5 + 46684659068175208500000*t^4 + 2098019884369707292500000*t^3 + 60456897697951047656250000*t^2 + 1013887978403544357187500000*t + 7541074078023508839843750000) - (84375000000*t^9 + 48599062500000*t^8 + 12441120000000000*t^7 + 1857838061775000000*t^6 + 178349008076227500000*t^5 + 11414115652960121250000*t^4 + 486992825793466608300000*t^3 + 13357257896090084976750000*t^2 + 213711960606395474906250000*t + 1519699776607166345343750000) * e + (156250000*t^8 + 80000000000*t^7 + 17920000000000*t^6 + 2293759898750000*t^5 + 183500767664125000*t^4 + 9395236829216000000*t^3 + 300647446875146935000*t^2 + 5497549712655715025000*t + 43980357470562760937500) * e ^ 2 + (125000*t^4 + 32000000*t^3 + 3072000000*t^2 + 131071973000*t + 2097150297500) * e ^ 3 + 25 * e ^ 4 := by
    unfold G; ring
  have hL : -(253125000000*t^9 + 156391875000000*t^8 + 42747840000000000*t^7 + 6788595408975000000*t^6 + 690576826589662500000*t^5 + 46684659068175208500000*t^4 + 2098019884369707292500000*t^3 + 60456897697951047656250000*t^2 + 1013887978403544357187500000*t + 7541074078023508839843750000) - (84375000000*t^9 + 48599062500000*t^8 + 12441120000000000*t^7 + 1857838061775000000*t^6 + 178349008076227500000*t^5 + 11414115652960121250000*t^4 + 486992825793466608300000*t^3 + 13357257896090084976750000*t^2 + 213711960606395474906250000*t + 1519699776607166345343750000) * (540*t + 34555) + (156250000*t^8 + 80000000000*t^7 + 17920000000000*t^6 + 2293759898750000*t^5 + 183500767664125000*t^4 + 9395236829216000000*t^3 + 300647446875146935000*t^2 + 5497549712655715025000*t + 43980357470562760937500) * (540*t + 34555) ^ 2 + (125000*t^4 + 32000000*t^3 + 3072000000*t^2 + 131071973000*t + 2097150297500) * (540*t + 34555) ^ 3 + 25 * (540*t + 34555) ^ 4 = -(168750000000*t^9 + 107792656250000*t^8 + 30306640000000000*t^7 + 4930739500100000000*t^6 + 512225565545743750000*t^5 + 35270368488883014750000*t^4 + 1611018569751063701000000*t^3 + 47099391048560971299125000*t^2 + 800172063415524312014750000*t + 6021349071258469590288734375) := by ring
  rw [hid]; exact chord _ _ _ _ _ _ e (by positivity) he heL (by positivity) (by positivity) (by positivity) (by norm_num) (by rw [hL]; nlinarith [show 0 < 168750000000*t^9 + 107792656250000*t^8 + 30306640000000000*t^7 + 4930739500100000000*t^6 + 512225565545743750000*t^5 + 35270368488883014750000*t^4 + 1611018569751063701000000*t^3 + 47099391048560971299125000*t^2 + 800172063415524312014750000*t + 6021349071258469590288734375 by positivity])
theorem r3 (t e : ℤ) (ht : 0 ≤ t) (he : 0 ≤ e) :
    0 < G (64 + t) (2025*t^2 + 259470*t + 8311935 + e) := by
  have hid : G (64 + t) (2025*t^2 + 259470*t + 8311935 + e) = 84375000000*t^9*e + 253125000000*t^9 + 156250000*t^8*e^2 + 48600937500000*t^8*e + 135208125000000*t^8 + 80000000000*t^7*e^2 + 12442080000000000*t^7*e + 31901760000000000*t^7 + 17920000000000*t^6*e^2 + 1858053138225000000*t^6*e + 4359078191025000000*t^6 + 2293760101250000*t^5*e^2 + 178376547193027500000*t^5*e + 379599826416862500000*t^5 + 125000*t^4*e^3 + 183500832464125000*t^4*e^2 + 11416319902001478750000*t^4*e + 21806643500312791500000*t^4 + 32000000*t^3*e^3 + 9395245123616000000*t^3*e^2 + 487105759776022128300000*t^3*e + 824275348000960540500000*t^3 + 3072000000*t^2*e^3 + 300647977716746935000*t^2*e^2 + 13360874840415298050450000*t^2*e + 19697466954072984279750000*t^2 + 131072027000*t*e^3 + 5497566699586956335000*t*e^2 + 213778166082492165299850000*t*e + 268581327829463224579500000*t + 25*e^4 + 2097153753500*e^3 + 43980574903284764777500*e^2 + 1520230046230940231225850000*e + 1578701645523911590940250000 := by
    unfold G; ring
  rw [hid]; positivity
theorem rbig (s e : ℤ) (hs : 0 ≤ s) (he : 0 ≤ e) :
    0 < G (1 + s) (3125*s^2 + 12500*s + 12500 + e) := by
  have hid : G (1 + s) (3125*s^2 + 12500*s + 12500 + e) = 189062500000000*s^12 + 4417187500000000*s^11 + 343750000000*s^10*e + 43357031250000000*s^10 + 5390625000000*s^9*e + 240666015625000000*s^9 + 156250000*s^8*e^2 + 34398437500000*s^8*e + 868976562500000000*s^8 + 1250000000*s^7*e^2 + 127531250000000*s^7*e + 2229717968750000000*s^7 + 4787500000*s^6*e^2 + 327468750000000*s^6*e + 4309497812500000000*s^6 + 13568750000*s^5*e^2 + 636898437500000*s^5*e + 6462053085937500000*s^5 + 125000*s^4*e^3 + 30165625000*s^4*e^2 + 952653906250000*s^4*e + 7546198046875000000*s^4 + 500000*s^3*e^3 + 47787500000*s^3*e^2 + 1079467187500000*s^3*e + 6772693945312500000*s^3 + 860000*s^2*e^3 + 55009375000*s^2*e^2 + 912840906250000*s^2*e + 4515064160156250000*s^2 + 1345000*s*e^3 + 46559375000*s*e^2 + 533759156250000*s*e + 2027181796875000000*s + 25*e^4 + 1172500*e^3 + 20499062500*e^2 + 158313562500000*e + 455709515625000000 := by
    unfold G; ring
  rw [hid]; positivity


theorem split3 (t D2 X : ℤ) :
    125 * D2 ≤ 2025 * X + 258930 * t + 8277370 - 0 ∨
      (2025 * X + 258930 * t + 8277375 ≤ 125 * D2 ∧ 125 * D2 ≤ 2025 * X + 258930 * t + 8277375 + (540 * t + 34555)) ∨
      2025 * X + 259470 * t + 8311935 ≤ 125 * D2 := by
  omega

/-- Finite check for 2 ≤ x ≤ 63, |d| ≤ 5x + 4. -/
def chk : Bool :=
  (List.range 62).all fun i => (List.range (5 * (i + 2) + 5)).all fun D => Hf ((i + 2 : ℕ) : ℤ) (D : ℤ) != 0

theorem chk_ok : chk = true := by decide +kernel

theorem Hf_abs (x d : ℤ) : Hf x d = Hf x (d.natAbs : ℤ) := by
  have h : (d.natAbs : ℤ) ^ 2 = d ^ 2 := Int.natAbs_sq d
  unfold Hf
  rw [show (d.natAbs : ℤ) ^ 4 = ((d.natAbs : ℤ) ^ 2) ^ 2 by ring, show d ^ 4 = (d ^ 2) ^ 2 by ring, h]

theorem small (x d : ℤ) (h2 : 2 ≤ x) (h63 : x ≤ 63) (hd : |d| ≤ 5 * x + 4) : Hf x d ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = n := ⟨x.toNat, by omega⟩
  rw [Hf_abs]
  have hD : d.natAbs ≤ 5 * n + 4 := by
    have : ((d.natAbs : ℕ) : ℤ) = |d| := Int.natCast_natAbs d
    omega
  have hc := chk_ok
  unfold chk at hc
  rw [List.all_eq_true] at hc
  have hi := hc (n - 2) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at hi
  have hj := hi d.natAbs (List.mem_range.mpr (by omega))
  rw [show n - 2 + 2 = n by omega] at hj
  simpa using hj

/-- Step 4: the only solution has x = 1. -/
theorem final (x a1 C : ℤ) (hx : 0 < x) (h1 : a1 * C = x ^ 4)
    (h2 : 5 * (25 * C ^ 2 - a1 ^ 2 - 15 * x ^ 2) ^ 2 = 81 * (4 * x ^ 2 * a1 ^ 2 + 1)) : x = 1 := by
  have hH : Hf x (a1 - 5 * C) = 0 := by
    unfold Hf
    linear_combination
      ((5 * (a1 - 5 * C) ^ 4 + 100 * x ^ 4 * (a1 - 5 * C) ^ 2 - 162 * x ^ 2 * (a1 - 5 * C) ^ 2 - 1620 * x ^ 6 +
        1125 * x ^ 4 - 81) + 12 * x ^ 2 * (a1 - 5 * C) * (a1 + 5 * C)) * h2 +
      (2880 * x ^ 4 * (a1 - 5 * C) ^ 2 - 20 * (5 * (a1 - 5 * C) ^ 2 - 81 * x ^ 2) *
        ((5 * (a1 - 5 * C) ^ 4 + 100 * x ^ 4 * (a1 - 5 * C) ^ 2 - 162 * x ^ 2 * (a1 - 5 * C) ^ 2 - 1620 * x ^ 6 +
          1125 * x ^ 4 - 81) + 12 * x ^ 2 * (a1 - 5 * C) * (a1 + 5 * C))) * h1
  by_contra hne
  have hx2 : 2 ≤ x := by omega
  generalize a1 - 5 * C = d at hH
  have hG : G x (125 * d ^ 2) = 0 := by rw [← HG, hH]; ring
  by_cases hbig : 25 * (x + 1) ^ 2 ≤ d ^ 2
  · obtain ⟨s, rfl⟩ : ∃ s, x = 1 + s := ⟨x - 1, by ring⟩
    have hr := rbig s (125 * d ^ 2 - (3125 * s ^ 2 + 12500 * s + 12500)) (by omega) (by nlinarith)
    rw [show 3125 * s ^ 2 + 12500 * s + 12500 + (125 * d ^ 2 - (3125 * s ^ 2 + 12500 * s + 12500)) =
      125 * d ^ 2 by ring, hG] at hr
    exact lt_irrefl 0 hr
  have hlt : |d| < 5 * x + 5 := abs_lt_of_sq_lt_sq (by nlinarith) (by omega)
  by_cases hsm : x ≤ 63
  · exact small x d hx2 hsm (by omega) hH
  obtain ⟨t, rfl⟩ : ∃ t, x = 64 + t := ⟨x - 64, by ring⟩
  have ht : 0 ≤ t := by omega
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  rcases split3 t (d ^ 2) (t ^ 2) with h | ⟨ha, hb⟩ | h
  · have hr := r1 t (2025 * t ^ 2 + 258930 * t + 8277370 - 125 * d ^ 2) ht (by linarith) (by linarith)
    rw [show 2025 * t ^ 2 + 258930 * t + 8277370 - (2025 * t ^ 2 + 258930 * t + 8277370 - 125 * d ^ 2) =
      125 * d ^ 2 by ring, hG] at hr
    exact lt_irrefl 0 hr
  · have hr := r2 t (125 * d ^ 2 - (2025 * t ^ 2 + 258930 * t + 8277375)) ht (by linarith) (by linarith)
    rw [show 2025 * t ^ 2 + 258930 * t + 8277375 + (125 * d ^ 2 - (2025 * t ^ 2 + 258930 * t + 8277375)) =
      125 * d ^ 2 by ring, hG] at hr
    exact lt_irrefl 0 hr
  · have hr := r3 t (125 * d ^ 2 - (2025 * t ^ 2 + 259470 * t + 8311935)) ht (by linarith)
    rw [show 2025 * t ^ 2 + 259470 * t + 8311935 + (125 * d ^ 2 - (2025 * t ^ 2 + 259470 * t + 8311935)) =
      125 * d ^ 2 by ring, hG] at hr
    exact lt_irrefl 0 hr

end OMA.A135064H2

namespace OMA.A135064H2

/-- A rational root of a monic integer sextic of this shape is an integer. -/
theorem int_root (t : ℚ) (A B C : ℤ) (h : t ^ 6 - A * t ^ 2 - B * t - C = 0) : ∃ z : ℤ, t = z := by
  refine ⟨t.num, ?_⟩
  have hz : (t.num : ℚ) = t * t.den := (Rat.mul_den_eq_num t).symm
  have hq : (t.num ^ 6 : ℤ) = (t.den : ℤ) * (A * t.num ^ 2 * t.den ^ 3 + B * t.num * t.den ^ 4 + C * t.den ^ 5) := by
    have : ((t.num : ℚ)) ^ 6 = (t.den : ℚ) * (A * (t.num : ℚ) ^ 2 * (t.den : ℚ) ^ 3 + B * t.num * (t.den : ℚ) ^ 4 +
        C * (t.den : ℚ) ^ 5) := by
      rw [hz]; linear_combination (t.den : ℚ) ^ 6 * h
    exact_mod_cast this
  have hcop : IsCoprime (t.den : ℤ) (t.num ^ 6) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact t.reduced
  have hu : IsUnit (t.den : ℤ) := hcop.isUnit_of_dvd' (dvd_refl _) ⟨_, hq⟩
  have h1 : t.den = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact_mod_cast h
    · have := t.den_pos; omega
  rw [← Rat.num_div_den t, h1]; simp

theorem two_dvd_of_sq {N : ℤ} (h : (2 : ℤ) ∣ N ^ 2) : (2 : ℤ) ∣ N := Int.prime_two.dvd_of_dvd_pow h

/-- Steps 1–2: an integer root forces n = 4. -/
theorem n_eq_four (N M z : ℤ) (hN : 0 < N) (hp : N ^ 2 + 4 = 5 * M ^ 2)
    (hz : z ^ 6 - 6000 * N ^ 2 * z ^ 2 - 36000 * N ^ 2 * M * z - 10000 * N ^ 4 = 0) : N = 4 := by
  have h2 : (2 : ℤ) ∣ z := Int.prime_two.dvd_of_dvd_pow (n := 6)
    ⟨3000 * N ^ 2 * z ^ 2 + 18000 * N ^ 2 * M * z + 5000 * N ^ 4, by linear_combination hz⟩
  have h5 : (5 : ℤ) ∣ z := (Nat.prime_iff_prime_int.mp Nat.prime_five).dvd_of_dvd_pow (n := 6)
    ⟨1200 * N ^ 2 * z ^ 2 + 7200 * N ^ 2 * M * z + 2000 * N ^ 4, by linear_combination hz⟩
  obtain ⟨s, rfl⟩ : (10 : ℤ) ∣ z := by omega
  have E : 100 * s ^ 6 = N ^ 4 + N ^ 2 * (60 * s ^ 2 + 36 * M * s) := by
    have : (10000 : ℤ) * (100 * s ^ 6 - (N ^ 4 + N ^ 2 * (60 * s ^ 2 + 36 * M * s))) = 0 := by
      linear_combination hz
    linear_combination (mul_eq_zero.mp this).resolve_left (by norm_num)
  -- N even
  have hN2 : (2 : ℤ) ∣ N := by
    have : (2 : ℤ) ∣ N ^ 2 * (N ^ 2 + 2 * (30 * s ^ 2 + 18 * M * s)) :=
      ⟨50 * s ^ 6, by linear_combination -E⟩
    rcases Int.prime_two.dvd_or_dvd this with h | h
    · exact two_dvd_of_sq h
    · exact two_dvd_of_sq ((dvd_add_left (dvd_mul_right 2 _)).mp h)
  obtain ⟨r, rfl⟩ := hN2
  have hM2 : (2 : ℤ) ∣ M := by
    have : (2 : ℤ) ∣ 5 * M ^ 2 := ⟨2 * r ^ 2 + 2, by linear_combination -hp⟩
    rcases Int.prime_two.dvd_or_dvd this with h | h
    · norm_num at h
    · exact two_dvd_of_sq h
  obtain ⟨m, rfl⟩ := hM2
  have hr : r ^ 2 + 1 = 5 * m ^ 2 :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination hp)
  have hr2 : (2 : ℤ) ∣ r := by
    rcases Int.even_or_odd r with ⟨p, hp'⟩ | ⟨p, hp'⟩
    · exact ⟨p, by omega⟩
    · exfalso
      subst hp'
      rcases Int.even_or_odd m with ⟨w, hw⟩ | ⟨w, hw⟩ <;> subst hw
      · have : 4 * p ^ 2 + 4 * p + 2 = 20 * w ^ 2 := by linear_combination hr
        omega
      · have : 4 * p ^ 2 + 4 * p + 2 = 20 * w ^ 2 + 20 * w + 5 := by linear_combination hr
        omega
  obtain ⟨a, rfl⟩ := hr2
  have hm : 4 * a ^ 2 + 1 = 5 * m ^ 2 := by linear_combination hr
  have E2 : 25 * s ^ 6 = 2 * (32 * a ^ 4 + 120 * a ^ 2 * s ^ 2 + 144 * a ^ 2 * m * s) :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination E)
  have hs2 : (2 : ℤ) ∣ s := by
    have : (2 : ℤ) ∣ 25 * s ^ 6 := ⟨_, E2⟩
    rcases Int.prime_two.dvd_or_dvd this with h | h
    · norm_num at h
    · exact Int.prime_two.dvd_of_dvd_pow h
  obtain ⟨b, rfl⟩ := hs2
  have hE : a ^ 4 + 15 * a ^ 2 * b ^ 2 + 9 * a ^ 2 * b * m = 25 * b ^ 6 :=
    mul_left_cancel₀ (by norm_num : (64 : ℤ) ≠ 0) (by linear_combination -E2)
  have ha : 0 < a := by omega
  obtain ⟨x, a1, C, hx, ha1, hC, rfl, h1, h2'⟩ := normal a m b ha hm hE
  have hx1 : x = 1 := final x a1 C hx h1 h2'
  subst hx1
  have : a1 = 1 := Int.eq_one_of_mul_eq_one_right ha1.le (by linear_combination h1 : a1 * C = 1)
  subst this
  norm_num

theorem lucas_eq_four (k : ℕ) (h : Nat.fib (2 * k) + Nat.fib (2 * k + 2) = 4) : k = 1 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp [Nat.fib] at h
    · rfl
  · have : Nat.fib 6 ≤ Nat.fib (2 * k + 2) := Nat.fib_mono (by omega)
    have h6 : Nat.fib 6 = 8 := by decide
    omega

end OMA.A135064H2

open OMA.A135064H2 in
theorem OMA.solution : OMA.R_oeis_a135064_R2.H2 := by
  intro k hk t ht
  have hpell := OMA.R_oeis_a135064_R2.lucas_pell k
  set N : ℕ := Nat.fib (2 * k) + Nat.fib (2 * k + 2) with hNdef
  set M : ℕ := Nat.fib (2 * k + 1)
  have hNpos : 0 < N := by
    have : 0 < Nat.fib (2 * k + 2) := Nat.fib_pos.mpr (by omega)
    omega
  obtain ⟨z, rfl⟩ := int_root t (6000 * (N : ℤ) ^ 2) (36000 * (N : ℤ) ^ 2 * M) (10000 * (N : ℤ) ^ 4)
    (by push_cast; linear_combination ht)
  have hz : z ^ 6 - 6000 * (N : ℤ) ^ 2 * z ^ 2 - 36000 * (N : ℤ) ^ 2 * M * z - 10000 * (N : ℤ) ^ 4 = 0 := by
    exact_mod_cast ht
  have h4 := n_eq_four N M z (by exact_mod_cast hNpos) (by exact_mod_cast hpell) hz
  exact hk (lucas_eq_four k (by exact_mod_cast h4))


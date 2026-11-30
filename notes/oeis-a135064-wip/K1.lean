import Mathlib
open Polynomial

namespace OMA.A135064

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
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_one, sub_self, zero_mul,
    sub_zero, one_mul, mul_one, zero_add, add_zero, eval_zero, mul_zero] at h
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

end OMA.A135064

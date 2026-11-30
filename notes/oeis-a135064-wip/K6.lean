import Mathlib
import W.K5
open Polynomial

namespace OMA.A135064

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

end OMA.A135064

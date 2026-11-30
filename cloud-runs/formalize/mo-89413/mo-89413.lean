import Mathlib

/-!
# Convexity of Jacobi's theta function with zero argument

Source: https://mathoverflow.net/questions/89413
Credit: ＠StanislavHronek94
Problem by Pascal Maillard (MathOverflow; CC BY-SA 3.0).

The question: *Define Jacobi's theta function with argument zero and nome q ...
θ(q) = 1 + 2 ∑_{n=1}^∞ (-1)^n q^{n²}. I am looking for a simple/standard/illuminating proof of
the fact that θ(q) is convex for q ∈ [0,1].* The request for a simple proof is not a mathematical
statement; this file states the fact itself.

Conventions: `θ` is the real function `q ↦ 1 + 2 ∑' n : ℕ, (-1)^(n+1) q^((n+1)^2)` (the source's
sum re-indexed from `n = 1`). The series converges absolutely exactly for `|q| < 1` and diverges at
`q = 1`, where the source's `θ(1)` can only mean the limit `0`; convexity on `[0, 1)` is
equivalent to convexity on `[0, 1]` of the continuous extension, so the statement is convexity on
`Set.Ico 0 1` (this also avoids Lean's value `0` for the `tsum` of a divergent series).
-/

namespace OMA.S_mo_89413

theorem main : ConvexOn ℝ (Set.Ico (0 : ℝ) 1)
    (fun q : ℝ => 1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)) := by
  sorry

end OMA.S_mo_89413

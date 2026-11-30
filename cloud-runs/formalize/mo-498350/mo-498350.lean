import Mathlib

/-!
# Proof of skew inequality for convex functions of Gaussian measure?

Source: https://mathoverflow.net/questions/498350
Credit: ＠StanislavHronek94
Problem by Drew Brady (MathOverflow; CC BY-SA 4.0).

The question: *Let X be a standard n-dimensional Gaussian random variable, and f : ℝⁿ → ℝ.
It is known (see Remark 2.4.2 in this paper) that if f is convex, then
𝔼 f(X) ≥ med(f(X)). Above, med(Z) denotes the (largest) median of Z. Is there a simple/direct
proof of this inequality?* The request for a simple proof is not a mathematical statement; this
file states the inequality itself.

Conventions: ℝⁿ is `Fin n → ℝ` for every `n : ℕ` (convexity does not depend on the norm), and the
law of the standard Gaussian vector `X` is the product measure `μ` of `n` copies of
`ProbabilityTheory.gaussianReal 0 1`, so `𝔼 f(X)` is `∫ x, f x ∂μ`. Convex means
`ConvexOn ℝ Set.univ f`. A convex `f` is bounded below by an affine function, so `𝔼 f(X)` exists
in `(-∞, ∞]` and the inequality is automatic when it is `+∞`; Lean's integral of a non-integrable
function is `0`, so the statement assumes `Integrable f μ` (the case the source's inequality is
about). A median of `Z = f(X)` is any `m` with `P(Z ≥ m) ≥ 1/2` and `P(Z ≤ m) ≥ 1/2`; the
largest median is itself a median and is at least every median, so *𝔼 Z ≥ largest median* is
equivalent to *𝔼 Z ≥ m for every median m*, which is what is stated.
-/

namespace OMA.S_mo_498350

theorem main : ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ),
    ConvexOn ℝ Set.univ f →
    MeasureTheory.Integrable f
      (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) →
    ∀ m : ℝ,
      (1 / 2 : ENNReal) ≤
        (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
          {x | m ≤ f x} →
      (1 / 2 : ENNReal) ≤
        (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
          {x | f x ≤ m} →
      m ≤ ∫ x, f x ∂(MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
  sorry

end OMA.S_mo_498350

import Mathlib

/-!
# Generalizing the fundamental theorem of projective geometry

Source: https://mathoverflow.net/questions/246936
Credit: ＠StanislavHronek94
Problem by alvarezpaiva (MathOverflow; CC BY-SA 3.0).

The question: *A basic theorem of projective geometry states that any bijection that sends real
projective n-space to itself and takes projective lines to projective lines is a projective
transformation ... Question. Is a bijection (or a homeomorphism) from an open convex subset of
ℝⁿ to itself that sends line segments to line segments the restriction of a projective
transformation?* This file states the affirmative answer for bijections (the stronger of the two
versions the source offers).

Conventions: ℝⁿ is `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`. The source does not restrict `n`,
but the theorem it generalizes needs dimension at least 2, and for `n = 1` every increasing
bijection of an interval sends segments to segments, so the claim would fail for trivial reasons;
`2 ≤ n` is the hypothesis the source intends. `U` is open and convex, and `f : ℝⁿ → ℝⁿ` restricts
to a bijection of `U` (`Set.BijOn f U U`; values off `U` are irrelevant). *Sends line segments to
line segments*: for `x, y ∈ U` the image of the segment `[x, y]` is a segment `[a, b]`. A
projective transformation of ℝⁿ ⊂ ℝPⁿ is a map `x ↦ (A x + b) / (⟪c, x⟫ + d)` with `A` linear,
`b c : ℝⁿ`, `d : ℝ`; `f` is the restriction of one if the denominator does not vanish on `U`
and the formula gives `f` there (invertibility of the underlying `(n+1) × (n+1)` matrix is then
automatic, because `f` maps `U` onto the open set `U`).
-/

namespace OMA.S_mo_246936

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    IsOpen U → Convex ℝ U → Set.BijOn f U U →
    (∀ x ∈ U, ∀ y ∈ U, ∃ a b, f '' segment ℝ x y = segment ℝ a b) →
    ∃ (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (b c : EuclideanSpace ℝ (Fin n)) (d : ℝ),
      ∀ x ∈ U, inner ℝ c x + d ≠ 0 ∧ f x = (inner ℝ c x + d)⁻¹ • (A x + b) := by
  sorry

end OMA.S_mo_246936

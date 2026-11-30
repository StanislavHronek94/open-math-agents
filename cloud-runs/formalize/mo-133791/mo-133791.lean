import Mathlib

/-!
# Intersection of localization with finitely generated subalgebra of fraction field

Source: https://mathoverflow.net/questions/133791
Credit: ＠StanislavHronek94
Problem by kedlaya (MathOverflow; CC BY-SA 3.0).

The question: *Let R be a (commutative) noetherian integral domain. Let I be a prime ideal of R.
Let S be a finitely generated R-subalgebra of Frac(R). • Is S ∩ R_I necessarily finitely
generated as an R-algebra? • If not, is the image of S ∩ R_I in R_I/IR_I = Frac(R/I) finitely
generated as an R/I-algebra? • If not, what if R is not just noetherian but excellent ...?*
This file states the affirmative answer to the first question. The second and third questions
are asked only *if not*, and are not stated here.

Conventions: `R : Type` is a commutative ring with `[IsDomain R]` and `[IsNoetherianRing R]`;
`Frac(R)` is `FractionRing R`; `S` is a `Subalgebra R (FractionRing R)` with `S.FG`. The
localization `R_I` is identified with its image in `Frac(R)`, the set of `x` such that
`x * b = a` for some `a b : R` with `b ∉ I`. `S ∩ R_I` is the `R`-subalgebra `T` whose elements
are exactly the elements of `S` lying in `R_I`, and *finitely generated as an R-algebra* is
`T.FG`.
-/

namespace OMA.S_mo_133791

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (I : Ideal R)
    (S : Subalgebra R (FractionRing R)), I.IsPrime → S.FG →
    ∃ T : Subalgebra R (FractionRing R),
      (∀ x, x ∈ T ↔ x ∈ S ∧ ∃ a b : R, b ∉ I ∧
        x * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a) ∧
      T.FG := by
  sorry

end OMA.S_mo_133791

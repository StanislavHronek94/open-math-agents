import Mathlib

/-!
# Analytic properties of periodic groups

Source: https://mathoverflow.net/questions/489923
Credit: ＠StanislavHronek94
Problem by Moishe Kohan (MathOverflow; CC BY-SA 4.0).

The question: *I have a couple of questions regarding analytical properties of finitely
generated periodic (i.e. groups with finite exponent) groups: • Is there an example of a finitely
generated periodic group which satisfies Haagerup Property? ... • Is there an example of a Tarski
monster group which does not have Property T? ... A periodic group is one where orders are
uniformly bounded.* This file states the affirmative answer to the first question; the second
question (Tarski monsters, Property T) is not stated here.

Conventions: groups are discrete, `G : Type`. *Finitely generated* is `Group.FG G`; *periodic*
is the source's definition, finite exponent: `Monoid.exponent G ≠ 0`. Finite groups are
finitely generated, periodic and have the Haagerup property, so the question is about infinite
groups (the source's examples, free Burnside groups and Tarski monsters, are infinite); the
statement asks for an infinite `G`. *Haagerup property* for a countable discrete group is taken
in its standard equivalent form: there is a proper conditionally negative definite function
`ψ : G → ℝ`, i.e. `ψ 1 = 0`, `ψ g⁻¹ = ψ g`, `∑ᵢ ∑ⱼ cᵢ cⱼ ψ (gᵢ⁻¹ gⱼ) ≤ 0` whenever the real
numbers `cᵢ` sum to `0`, and every sublevel set `{g | ψ g ≤ R}` is finite (properness for a
discrete group). A finitely generated group is countable, so this form applies.
-/

namespace OMA.S_mo_489923

theorem main : ∃ (G : Type) (_ : Group G), Infinite G ∧ Group.FG G ∧ Monoid.exponent G ≠ 0 ∧
    ∃ ψ : G → ℝ, ψ 1 = 0 ∧ (∀ g, ψ g⁻¹ = ψ g) ∧
      (∀ (n : ℕ) (c : Fin n → ℝ) (g : Fin n → G), ∑ i, c i = 0 →
        ∑ i, ∑ j, c i * c j * ψ ((g i)⁻¹ * g j) ≤ 0) ∧
      ∀ R : ℝ, {g : G | ψ g ≤ R}.Finite := by
  sorry

end OMA.S_mo_489923

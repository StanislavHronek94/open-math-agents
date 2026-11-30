# mo-489923: Analytic properties of periodic groups

- Source: https://mathoverflow.net/questions/489923, Moishe Kohan, 2025-03-23, score 6, 0 answers (dump row: `source_row.txt`). License CC BY-SA 4.0.
- File: `mo-489923.lean`, sha256 `330316e02d307142a17f6d4b0b0dd7ccc769bea5e021a33d6a7cec0f4447f5e8`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-489923); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 1,007 chars, not cut)

> I have a couple of questions regarding analytical properties of finitely generated periodic (i.e. groups with finite exponent) groups:
>
> • Is there an example of a finitely generated periodic group which satisfies Haagerup Property?
>
> (Damian Osajda in "Group cubization" proved than many free Burnside groups do not have Property T since they act with unbounded orbits on CAT(0) cube complexes. Of course, there are also many examples of infinite finitely generated amenable torsion groups, for instance, some of Grigorchuk groups.)
>
> • Is there an example of a Tarski monster group which does not have Property T?
>
> (There is continuum of isomorphism classes of Tarski monsters which satisfy Property T.)
>
> Edit. A torsion group is a group where all elements have finite order. A periodic group is one where orders are uniformly bounded. Grigorchuk groups that I mentioned above are torsion but not periodic. Free Burnside groups and Tarsky monsters are examples of periodic groups (groups of finite exponent).

## Pre-checks

- Definite claim: *Is there an example of a finitely generated periodic group which satisfies Haagerup Property?* (yes/no existence). Stated as the affirmative answer. The second bullet (Tarski monsters without Property T) is a separate question and is not stated.
- Printed slip: no computable data; not applicable.
- Trivial: the literal question is trivial for finite groups (every finite group is f.g., has finite exponent, and has the Haagerup property, e.g. ψ = 0 is proper because G is finite). This is the degenerate case below. With "infinite" it is not trivial (asked by the author as open).
- Degenerate objects: finite G satisfies the literal question. The source clearly means infinite groups: the context is free Burnside groups, Tarski monsters, and "infinite finitely generated amenable torsion groups". Hence the hypothesis `Infinite G`, stated in the docstring.

## Conventions (each also in the module docstring)

1. Discrete group `G : Type` with `Group G` (the ∃ binder makes it a local instance).
2. Finitely generated = `Group.FG G`; periodic = finite exponent (`Monoid.exponent G ≠ 0`), the source's own definition in the Edit.
3. `Infinite G` (degenerate case above).
4. Haagerup property = there is a proper conditionally negative definite ψ : G → ℝ: ψ 1 = 0, ψ(g⁻¹) = ψ(g), Σᵢⱼ cᵢcⱼψ(gᵢ⁻¹gⱼ) ≤ 0 whenever Σcᵢ = 0 (all finite families), and {g | ψ g ≤ R} finite for all R. For countable discrete groups this is the standard equivalent of the Haagerup property (a-T-menability), and an f.g. group is countable. Choosing it avoids defining unitary representations with almost invariant vectors and C₀ coefficients, which Mathlib does not have.

## Findings

None.

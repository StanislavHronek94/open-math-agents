# mo-39048: Second cohomology group

- Source: https://mathoverflow.net/questions/39048, Victor Mazurov, 2010-09-17, score 4, 0 answers (dump row: `source_row.txt`). License: CC BY-SA 3.0 per the dump's meta; a 2010 post may originally be 2.5 (same caveat as mo-47105).
- File: `mo-39048.lean`, sha256 `e5c093f319cbcf7f63add9a92d556ecd7afe985d2413ea24df081c1973506e67`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-39048); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 309 chars, not cut)

> Dear Forum,
>
> Let A be an associative division algebra (i.e. a skew field), G a subgroup of the multiplicative group of A and E an extension of the additive group A+ of A by G such that G acts on A+ by multiplication in A. Is it true that E always splits? In other words is H^(G,A)=0? Best wishes, V.D. Mazurov

## Pre-checks

- Definite claim: *Is it true that E always splits?* (yes/no). Stated as the affirmative answer. The printed `H^(G,A)` lacks its degree; the title ("Second cohomology group") and "in other words" fix it as H²(G, A), which is equivalent to the splitting statement. The file states the splitting form, which is printed without a slip.
- Printed slip: the missing exponent above; no effect on the statement. No computable data.
- Trivial: no in general. HYPOTHESIS (by hand): it is easy when G has a central element z ≠ 1 (then z − 1 acts invertibly on A and kills cohomology), and for finite G (A is uniquely divisible in characteristic 0, and G has no p-torsion in characteristic p). Neither covers all G.
- Degenerate objects: G trivial gives E ≅ A+, split. Nothing to exclude.

## Conventions (each also in the module docstring)

1. `A : Type`, `[DivisionRing A]`; `G : Subgroup Aˣ`.
2. Extension: `E : Type`, `[Group E]`, injective `i : Multiplicative A →* E`, surjective `π : E →* G`, `i.range = π.ker`.
3. Action "by multiplication in A": left multiplication, `e * i(a) * e⁻¹ = i(π(e) · a)`. The source does not say left or right. Right multiplication a ↦ a·g⁻¹ is the same situation in the opposite division ring, so quantifying over all A covers both.
4. Splits: `∃ s : G →* E, ∀ g, π (s g) = g`.

## Findings

None beyond the hand remarks.

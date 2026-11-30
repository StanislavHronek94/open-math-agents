# mo-133791: Intersection of localization with finitely generated subalgebra of fraction field

- Source: https://mathoverflow.net/questions/133791, kedlaya, 2013-06-14, score 10, 1 answer (dump row: `source_row.txt`). License CC BY-SA 3.0 (per the dump's meta).
- File: `mo-133791.lean`, sha256 `958ddec70f547ba044d20fda124172fa4ca592594fdd287075ded4548d807d49`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-133791); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 452 chars, not cut)

> Let $R$ be a (commutative) noetherian integral domain. Let $I$ be a prime ideal of $R$. Let $S$ be a finitely generated $R$-subalgebra of $\mathrm{Frac}(R)$.
>
> • Is $S \cap R_I$ necessarily finitely generated as an $R$-algebra?
>
> • If not, is the image of $S \cap R_I$ in $R_I/IR_I = \mathrm{Frac}(R/I)$ finitely generated as an $R/I$-algebra?
>
> • If not, what if $R$ is not just noetherian but excellent (e.g., a finitely generated algebra over a field)?

## Pre-checks

- Definite claim: *Is $S \cap R_I$ necessarily finitely generated as an $R$-algebra?* (yes/no). Stated as the affirmative answer. Bullets 2 and 3 are conditional follow-ups ("If not") and are not stated.
- Printed slip: no computable data. Hand example (not a proof): R = k[x,y], I = (x), S = R[1/(xy)] gives S ∩ R_I = R[1/y], finitely generated; the obvious example does not refute it.
- Trivial: no. Intersections of finitely generated algebras need not be finitely generated in general, and R_I itself is usually not finitely generated over R.
- Degenerate objects: I = ⊥ (prime in a domain) gives R_I = Frac(R) and S ∩ R_I = S, finitely generated; fine. I = ⊤ is excluded by primality. R a field: everything equals R. Nothing breaks.

## Conventions (each also in the module docstring)

1. `R : Type`, `[CommRing R] [IsDomain R] [IsNoetherianRing R]`; Frac(R) = `FractionRing R`.
2. S = `Subalgebra R (FractionRing R)` with `S.FG`.
3. R_I inside Frac(R) = {x | ∃ a b, b ∉ I, x·b = a}. Written out to avoid a proof term inside the statement (Mathlib's `Localization.subalgebra.ofField` needs one).
4. S ∩ R_I = the subalgebra T with exactly those elements; conclusion `T.FG`. The ∃ T is harmless: the membership condition determines T uniquely, and the set is a subalgebra.

## Findings

HYPOTHESIS: the question's own follow-ups ("If not, ...") suggest the author expected a negative answer, and the post has one answer. `main` may be a disproof target; the local session should read the MO answer.

# mo-67402: Torsion - subgroup and quotient

- Source: https://mathoverflow.net/questions/67402, Michael, 2011-06-10, score 9, 3 answers (dump row: `source_row.txt`). License CC BY-SA 3.0 (per the dump's meta).
- File: `mo-67402.lean`, sha256 `522dc3dde310a320e560c23a65423c6b193fbbbbca3b8614ee67b8978321ee51`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-67402); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 393 chars, not cut)

> Let $G$ be a finitely generated pro-$p$ group.
> Let $T$ be the set of all torsion elements in $G$.
>
>  • Is it possible for $T$ to be a non-closed subgroup?
>
> Anyway,
>
>  • Can $G/\overline{\langle T\rangle}$ have torsion?
>
> For any finitely generated abelian (more generally, powerful) pro-$p$ group $G$, I know that 1. and 2. have negative answers: $T$ is finite and $G/T$ is torsion-free.
>
> Thanks.

## Pre-checks

- Definite claim: *Can $G/\overline{\langle T\rangle}$ have torsion?* (yes/no existence question). Stated as the affirmative answer (∃ such G). The first question is a separate yes/no question and is not stated. The second is introduced by "Anyway", so it is asked whatever the first answer is. Picking one question is needed because the file holds exactly one theorem. A conjunction would make a disproof ambiguous.
- Printed slip: no computable data; not applicable.
- Trivial: no. Small examples (by hand, not a proof): ℤ_p × C_p has cl⟨T⟩ = C_p and quotient ℤ_p, which is torsion-free. The pro-2 dihedral group ℤ_2 ⋊ C_2 is generated topologically by its involutions, so the quotient is trivial. Neither is an example. The source says the abelian and powerful cases always fail.
- Degenerate objects: the trivial group, and any G whose torsion generates a dense subgroup, has a trivial quotient. These give no example, so the existential is not satisfied trivially. The torsion set includes the identity (`IsOfFinOrder 1`), as in the source's "all torsion elements".

## Conventions (each also in the module docstring)

1. Profinite group: an object `G : ProfiniteGrp.{0}`. Restricting to universe 0 loses nothing for an existence statement. A topologically finitely generated profinite group has at most continuum many elements, so any example has a copy in `Type`.
2. Pro-p: `p.Prime` and every open normal subgroup has index `p ^ k` for some k. For profinite groups this is the standard equivalent of being an inverse limit of finite p-groups.
3. Finitely generated = topologically: ∃ finite S with `(Subgroup.closure S).topologicalClosure = ⊤`.
4. T = `{x | IsOfFinOrder x}`; cl⟨T⟩ = `(Subgroup.closure T).topologicalClosure`.
5. "G/cl⟨T⟩ has torsion" = there is a non-identity element of finite order in the quotient. Written without forming the quotient type: ∃ g ∉ cl⟨T⟩, ∃ n > 0, gⁿ ∈ cl⟨T⟩.

## Findings

None.

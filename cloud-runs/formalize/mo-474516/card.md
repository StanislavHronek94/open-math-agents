# mo-474516: Homological criterion for finite generation

- Source: https://mathoverflow.net/questions/474516, Diana, 2024-07-05, score 3, 0 answers (dump row: `source_row.txt`). License CC BY-SA 4.0.
- File: `mo-474516.lean`, sha256 `a991c274834ef8450cfb2192fb9b909b770cac0c70fae7f880d20803b1ec4f9e`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`). A first draft quantified over `A : Rep ℤ G` and failed with a ℤ-module instance mismatch (`AddCommGroup.toIntModule` vs `A.hV2`); the saved version quantifies over `V` and `ρ` and uses `Rep.of ρ`.
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-474516); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 338 chars, not cut)

> Let $G$ be a (discrete) group. Assume that for all finitely generated $\mathbb{Z}[G]$-modules $M$, the homology group $H_1(G;M)$ is finitely generated. Does it follow that $G$ is finitely generated?
>
> More generally, I’m trying to find a “homological” criterion for finite generation, so any variant of the above would also be of interest.

## Pre-checks

- Definite claim: the first paragraph (yes/no). Stated as the affirmative answer. The second paragraph is open-ended and not stated.
- Printed slip: no computable data. Sanity by hand: for G = ℚ and M = ℤ, H₁ = ℚ is not finitely generated, so the hypothesis fails there and ℚ is no counterexample.
- Trivial: no. HYPOTHESIS (by hand, Shapiro's lemma): taking M = ℤ[G/H] shows the hypothesis forces every subgroup H to have finitely generated abelianization. That does not by itself give finite generation of G.
- Degenerate objects: the trivial group and finite groups are finitely generated; nothing to exclude. The zero module is allowed and harmless.

## Conventions (each also in the module docstring)

1. `G : Type`, `[Group G]`, discrete.
2. ℤ[G]-module = `V : Type`, `[AddCommGroup V]`, `ρ : Representation ℤ G V`; finitely generated = `Module.Finite (MonoidAlgebra ℤ G) ρ.asModule`. Universe 0 for V is enough (f.g. modules are quotients of ℤ[G]ⁿ).
3. H₁(G; M) = `groupHomology (Rep.of ρ) 1`; "finitely generated" = `Module.Finite ℤ` (as an abelian group). The source does not say over which ring; H₁(G; M) is only an abelian group in general, so ℤ is the only reading.
4. Conclusion `Group.FG G`.

## Findings

None beyond the hand remarks above.

# mo-297937: Inverse Galois problem for $2$-groups with an involution as complex conjugation

- Source: https://mathoverflow.net/questions/297937, orangeskid, 2018-04-15, score 10, 0 answer(s) (dump row: `source_row.txt`). License CC BY-SA 3.0 (per the dump's meta, post before 2018-05-02).
- File: `mo-297937.lean`, sha256 `d6f82cd229b1195bcea05a2053265fccc978ab46053f5cd39089b551c787e8fb`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-297937); absent from the PR-title set as refreshed at 11:24 UTC.

## Verbatim source (whole body, 313 chars, not cut)

> It is known that the inverse Galois problem for solvable groups was solved by Shafarevich. My question is the following: given $G$ a finite $2$-group and $s$ an element of order $2$ in $G$. Can we find a Galois extension $K$ of $\mathbb{Q}$ with Galois group $G$ such that $s$ "is" the complex conjugation on $K$?

## Pre-checks

- Definite claim: *given G a finite 2-group and s an element of order 2 in G. Can we find a Galois extension K of ℚ with Galois group G such that s "is" the complex conjugation on K?* (yes/no, for all G and s). Stated as the affirmative answer.
- Printed slip: no computable data in the source. Hand check of the smallest case: G = C₂, K = ℚ(i) works.
- Trivial: no; it is an inverse Galois problem with a prescribed local condition at the real place.
- Degenerate objects: the trivial group has no element of order 2, so the statement is vacuous there. `orderOf s = 2` excludes s = 1. Nothing else to exclude.

## Conventions (each also in the module docstring)

1. `G : Type`, `[Group G] [Finite G]`, 2-group = `∃ n, Nat.card G = 2 ^ n`; `orderOf s = 2`.
2. K = `IntermediateField ℚ ℂ` with `FiniteDimensional ℚ K` and `IsGalois ℚ K`. Every finite Galois extension of ℚ embeds in ℂ, and its image is a normal subfield, hence stable under conjugation.
3. The source puts "is" in quotes: complex conjugation depends on the embedding only up to conjugacy, and after fixing K ⊆ ℂ it is a definite element. Stated as: ∃ isomorphism φ : Gal(K/ℚ) ≃* G and σ ∈ Gal(K/ℚ) equal to conjugation on K, with φ σ = s. Because φ is existentially quantified, this is the same as asking that conjugation corresponds to s under some identification of the Galois group with G.

## Findings

None.

# mo-33928: A question about connected inner limiting sets

- Source: https://mathoverflow.net/questions/33928, Garabed Gulbenkian, 2010-07-30, score 3, 1 answer(s) (dump row: `source_row.txt`). License CC BY-SA 3.0 (per the dump's meta, post before 2018-05-02).
- File: `mo-33928.lean`, sha256 `b0357040875229e988afd3db0d65d4ebb5ef42bb4e27d283c88369c4162f24f6`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-33928); absent from the PR-title set as refreshed at 11:24 UTC.

## Verbatim source (whole body, 379 chars, not cut)

> Let M be a finite-dimensional Euclidean space or an infinite-dimensional separable Banach space.
> An inner limiting subset of M is a countable intersection of open subsets of M-these sets are
> usually called "G-delta" sets nowadays. Does every infinite connected inner limiting subset of M
> contain an infinite connected proper subset H and a point p that is not a limit point of H?

## Pre-checks

- Definite claim: *Does every infinite connected inner limiting subset of M contain an infinite connected proper subset H and a point p that is not a limit point of H?* (yes/no). Stated as the affirmative answer.
- Printed slip: no computable data. Hand examples (not proofs): for S an interval in ℝ, H = a proper closed subinterval and p a point outside it work; for S a compact indecomposable continuum, H = a non-degenerate proper subcontinuum (closed) and any p ∈ S \ H work.
- Trivial: no. For well-behaved S it is easy, but connected G_δ sets can be punctiform (contain no non-degenerate continua), and the source asks about all of them.
- Degenerate objects: finite S is excluded by the source ("infinite"); a single point is connected but has no infinite subset. M of dimension 0 has no infinite subsets, so the statement is vacuous there. The empty set is not connected in Mathlib's `IsConnected` (which requires non-emptiness), matching the source's infinite sets.

## Conventions (each also in the module docstring)

1. M = any separable real Banach space (`NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`, `SeparableSpace`). The source's two cases together are exactly these up to linear homeomorphism, and the statement is topological.
2. Inner limiting set = `IsGδ S`.
3. S contains H and p: `H ⊆ S`, `H ≠ S`, `H.Infinite`, `IsConnected H`, `p ∈ S`. The source says S 'contains ... a point p'; p is not required to lie outside H.
4. p is not a limit point of H: `p ∉ closure (H \ {p})`.

## Findings

None. The post has one answer; the local session should read it.

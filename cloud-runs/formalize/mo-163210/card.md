# mo-163210: Products of spaces containing no copies of $\ell_2(\Gamma)$

- Source: https://mathoverflow.net/questions/163210, M.González, 2014-04-12, score 6, 0 answer(s) (dump row: `source_row.txt`). License CC BY-SA 3.0 (per the dump's meta, post before 2018-05-02).
- File: `mo-163210.lean`, sha256 `77c4a8b133c662bf93c484e3a08c3d2b512972c6b6571045266b4b0ff90c8451`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-163210); absent from the PR-title set as refreshed at 11:24 UTC.

## Verbatim source (whole body, 379 chars, not cut)

> Given an infinite set $\Gamma$, I would like to know if the class of Banach spaces containing no copies of $\ell_2(\Gamma)$ is stable under finite products. 
> 
> When $\Gamma$ is countable the answer is positive. This is a well-known result that can be proved using the fact that a Banach space contains no copies of $\ell_2$ if and only if it is totally incomparable with $\ell_2$.

## Pre-checks

- Definite claim: *I would like to know if the class of Banach spaces containing no copies of ℓ₂(Γ) is stable under finite products* (yes/no, for a given infinite Γ). Stated as the affirmative answer for all infinite Γ.
- Printed slip: no computable data; not applicable.
- Trivial: no. The source says the countable case uses total incomparability with ℓ₂, a tool that is not available in the same way for uncountable Γ.
- Degenerate objects: Γ finite would make ℓ₂(Γ) finite-dimensional, where the claim fails for trivial reasons (ℝ × ℝ contains ℓ₂ of two points, ℝ does not); the source assumes Γ infinite and the statement has `[Infinite Γ]`. The zero space contains no copy.

## Conventions (each also in the module docstring)

1. Real Banach spaces `X Y : Type` (the source does not fix the scalar field; the real case is stated).
2. ℓ₂(Γ) = `lp (fun _ : Γ => ℝ) 2`, `Γ : Type`, `[Infinite Γ]`.
3. *Z contains a copy of ℓ₂(Γ)* = ∃ continuous linear T : ℓ₂(Γ) → Z and c > 0 with c‖x‖ ≤ ‖T x‖ (an isomorphism onto a closed subspace).
4. Finite products: stated for two factors, `X × Y` with Mathlib's sup norm. The general finite case follows by induction, and the property does not depend on the choice of equivalent product norm.

## Findings

None.

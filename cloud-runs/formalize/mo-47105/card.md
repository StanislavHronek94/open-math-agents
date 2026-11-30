# mo-47105: Nonexpansive multi-valued maps in ℓ²

- Source: https://mathoverflow.net/questions/47105, TCL, 2010-11-23, score 7, 1 answer (dump row: `source_row.txt`). License: CC BY-SA 3.0 per the dump's meta (posts before 2018-05-02); MathOverflow posts from 2010 may originally be under 2.5. The local session should check which one the site expects.
- File: `mo-47105.lean`, sha256 `0212f9f0436e2b7cc6a7512d41f3d50c11e81407a6d77c094ea88a1e4b0a229f`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`). A first version used the deprecated name `EMetric.hausdorffEdist`, which gave a deprecation warning. It was renamed to `Metric.hausdorffEDist` before the saved run.
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-47105); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 694 chars, not cut)

> Let $C$ be a nonempty bounded closed convex subset, say the unit ball, of $\ell^2(\mathbb{N})$. Let $T: C\to 2^C$ be a map such that $T(x)$ is nonempty closed for each $x$, and that $$D(Tx,Ty)\le \|x-y\|$$ for all $x,y\in C$, where $D$ is the Hausdorff metric defined by $$D(A,B)=\inf\lbrace r>0: N_r(A)\supset B, N_r(B)\supset A\rbrace,$$ $N_r(S) =\lbrace x\in C: d(x,S)\lt r\rbrace$ being the $r$-neighborhood of $S$.
>
> The question is whether $T$ has a fixed point, i.e. a point $x\in C$ such that $x\in Tx$.
>
> The answer is yes if $T$ is a contraction, i.e. replacing the $\le \|x-y\|$ by $\le \lambda \|x-y\|$ for some $0\le\lambda<1$ in the definition; or if $Tx$ is compact for each $x$.

## Pre-checks

- Definite claim: *The question is whether $T$ has a fixed point* (yes/no). Stated as the affirmative answer.
- Printed slip: no computable data; not applicable.
- Trivial: no. The source itself names the two easier cases (contractions; compact values), and neither applies.
- Degenerate objects: C = ∅ is excluded by the source ("nonempty"), and the statement keeps that hypothesis. Empty values T x = ∅ are excluded ("nonempty closed"); without that, a map with all values empty would be a trivial counterexample. Unbounded C is excluded ("bounded"); translations of a line would otherwise be counterexamples.

## Conventions (each also in the module docstring)

1. ℓ²(ℕ) = `lp (fun _ : ℕ => ℝ) 2` (real scalars). Complex ℓ² is, as a real Hilbert space, isometrically isomorphic to real ℓ²(ℕ ⊔ ℕ) ≅ ℓ²(ℕ), and all hypotheses use only real convexity and the metric. So the real case is equivalent.
2. C: an arbitrary nonempty, bounded (`Bornology.IsBounded`), closed, convex set (the source's setting; "say the unit ball" is an example).
3. T: a function `ℓ² → Set ℓ²`; for x ∈ C, T x is nonempty, closed and ⊆ C (`T : C → 2^C`).
4. D = Hausdorff distance = `Metric.hausdorffEDist`. Restricting the neighbourhoods N_r to C does not change it, because both sets lie in C. The values are bounded, so the extended distance is finite.
5. Fixed point: ∃ x ∈ C, x ∈ T x.

## Findings

None.

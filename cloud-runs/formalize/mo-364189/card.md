# mo-364189: When is the intersection of two determinantal ideals equal to the product?

- Source: https://mathoverflow.net/questions/364189, A. Almousa, 2020-06-26, score 4, 1 answer(s) (dump row: `source_row.txt`). License CC BY-SA 4.0.
- File: `mo-364189.lean`, sha256 `187716177cf227c6410c1ddd833fd61f2c46b14311e4cd74c0ee0d8dae8f254e`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-364189); absent from the PR-title set as refreshed at 11:24 UTC.

## Verbatim source (whole body, 798 chars, not cut)

> Let $S = k[x_{i,j}\mid 1\leq i\leq n, 1\leq j\leq m]$ be a polynomial ring over an arbitrary field $k$. Let $M$ be a generic $n\times m$ matrix of indeterminates in the ring $S$ where $n\leq m$. For any $k\leq n$, let $M'$ denote the matrix $M$ with column $k$ removed and let $M_k$ denote the matrix $M$ restricted to columns $1, \ldots, k$. Consider the ideals $J_1 = I_n(M')$, the ideal of maximal minors of $M'$, and $J_2 = I_k(M_k)$, the ideal of maximal minors of $M_k$. I need to show that
> 
> $$
> J_1\cap J_2 = J_1\cdot J_2
> $$
> 
> or, equivalently,
> 
> $$
> Tor_1(S/J_1,S/J_2) = 0.
> $$
> 
> I feel like this must follow somehow from the fact that NO determinants in $J_1$ contain variables from column $k$, but EVERY determinant in $J_2$ contains variables from column $k$, but I am not sure how to show it.

## Pre-checks

- Definite claim: *I need to show that $J_1\cap J_2 = J_1\cdot J_2$* for the two determinantal ideals defined in the body (a "prove that" request). Stated as that equality, for every field, n ≤ m and 1 ≤ k ≤ n.
- Printed slip: `check.py` (sympy Gröbner bases over ℚ; intersection by elimination) verifies both inclusions for (n, m, k) = (1,1,1), (1,2,1), (2,2,1), (2,2,2), (2,3,1), (2,3,2), (2,4,1), (2,4,2): all True (`check.out.txt`). No slip found on these cases. Larger cases were not run.
- Trivial: no. The inclusion J₁J₂ ⊆ J₁ ∩ J₂ is formal; the reverse is the Tor₁ vanishing the asker could not prove.
- Degenerate objects: m = n: M' has n − 1 columns, so I_n(M') = 0 and both sides are 0 (covered: the generating set is empty or consists of zero determinants). k = 0 is excluded (`1 ≤ k`): the source numbers columns from 1 and removes column k, so k ≥ 1 is intended. n = 0 is excluded by 1 ≤ k ≤ n.

## Conventions (each also in the module docstring)

1. Field `K : Type` (renamed from the source's k, which clashes with the column index); S = `MvPolynomial (Fin n × Fin m) K`, generic entry `X (i, j)`.
2. Indices from 0: the source's column k is index k − 1, expressed as `(c j : ℕ) + 1 ≠ k`; the source's columns 1..k are indices `< k`.
3. J₁ = span of n×n determinants on all rows and any n-tuple of columns avoiding column k; J₂ = span of k×k determinants on any k-tuple of rows and of the first k columns. Tuples (functions) instead of subsets: repeats give 0 and reorderings change the sign, so the generated ideals are the ideals of maximal minors.
4. Intersection = `⊓`, product = ideal product `*`.

## Findings

HYPOTHESIS: true in general (supported only by the eight small cases above).

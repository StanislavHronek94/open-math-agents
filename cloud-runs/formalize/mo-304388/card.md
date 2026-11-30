# mo-304388: Higher degree of Hilbert's irreducibility theorem

- Source: https://mathoverflow.net/questions/304388, Adam Przeździecki, 2018-07-06, score 2, 1 answer(s) (dump row: `source_row.txt`). License CC BY-SA 4.0.
- File: `mo-304388.lean`, sha256 `c03f3afd64e115f2257b22feae8e5be424c7777244960d6ce8c70823f87707cf`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-304388); absent from the PR-title set as refreshed at 11:24 UTC.

## Verbatim source (whole body, 791 chars, not cut)

> A basic form of Hilbert's irreducibility theorem can be formulated as follows:
> 
> Let $f(t,x)\in\mathbb{Q}[t,x]\setminus\mathbb{Q}[t]$ be an irreducible polynomial. There exist infinitely many linear polynomials $p(t)\in\mathbb{Q}[t]$, $p(t)=t-t_0$ such that $(p(t),f(t,x))$ is a maximal ideal of $\mathbb{Q}[t,x]$.
> 
> My question is: can we drop the "linear" assumption above and have polynomials $p(t)$ of arbitrarily high degree? More precisely, is the following true:
> 
>  Let $f(t,x)\in\mathbb{Q}[t,x]\setminus\mathbb{Q}[t]$ be an irreducible polynomial. Let $n$ be a positive integer. There exists a polynomial $p(t)\in\mathbb{Q}[t]$ such that $\deg p(t)>n$ and $(p(t),f(t,x))$ is a maximal ideal of $\mathbb{Q}[t,x]$.
> 
> Of course $p(t)$ must be irreducible itself, but that's far from enough.

## Pre-checks

- Definite claim: the displayed statement: *Let $f(t,x)\in\mathbb{Q}[t,x]\setminus\mathbb{Q}[t]$ be an irreducible polynomial. Let $n$ be a positive integer. There exists a polynomial $p(t)\in\mathbb{Q}[t]$ such that $\deg p(t)>n$ and $(p(t),f(t,x))$ is a maximal ideal of $\mathbb{Q}[t,x]$* (asked as "is the following true"). Stated as written.
- Printed slip: no computable data in the source. Hand example: f = x − t gives ℚ[t,x]/(p, f) ≅ ℚ[t]/(p), a field for every irreducible p, and irreducible p of every degree exist; consistent.
- Trivial: no in general: (p, f) is maximal iff f stays irreducible over the number field ℚ[t]/(p) at the root of p, a Hilbert-irreducibility statement over varying number fields.
- Degenerate objects: f ∈ ℚ[t] is excluded by the source and by `0 < f.natDegree` (for such f the ideal (p, f) is never maximal in a 2-dimensional ring unless it is the unit ideal). n = 0 is included; it is implied by n = 1.

## Conventions (each also in the module docstring)

1. ℚ[t,x] = `Polynomial (Polynomial ℚ)` (outer variable x, inner variable t).
2. f ∉ ℚ[t] ⇔ `0 < f.natDegree`.
3. p(t) ∈ ℚ[t] embedded as `Polynomial.C p`; deg p > n is `n < p.natDegree`.
4. (p, f) = `Ideal.span {Polynomial.C p, f}`; maximal = `Ideal.IsMaximal`.

## Findings

None.

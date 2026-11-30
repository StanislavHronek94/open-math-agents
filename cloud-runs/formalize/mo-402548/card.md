# mo-402548: intersection of two height 2 primes must contain a non-zero prime?

- Source: https://mathoverflow.net/questions/402548, user "user 1", 2021-08-26, score 3, 0 answers (dump row: `source_row.txt`). License CC BY-SA 4.0. The mathematical question is Kaplansky's, quoted in the post.
- File: `mo-402548.lean`, sha256 `ba54a3bfbc59bf1c57fd66467a82ab9539b9f6e19f27f22a11c022bb9bbd36eb`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-402548); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 292 chars, not cut)

> I saw in some contexts the following statement, which I do not have a reference for this:
>
> "Kaplansky asked if in a Noetherian domain the intersection
> of two height 2 primes must contain a non-zero prime."
>
> What is the motivation of this question?
> Can you please give a reference?
>
> Thank you.

## Pre-checks

- Definite claim: the quoted yes/no question *in a Noetherian domain the intersection of two height 2 primes must contain a non-zero prime*. The post's own requests (motivation, reference) are not statements; the docstring says this. Borderline for the "definite claim" rule because the claim is quoted rather than asserted by the asker; it is still a definite yes/no question, stated as its affirmative answer.
- Printed slip: no computable data. A sanity example (by hand, not a proof of anything): in k[x,y,z,w], P = (x,y), Q = (z,w) are height 2 and P ∩ Q contains the prime (xz + yw) (xz + yw is irreducible in a UFD), so the conclusion holds there; the statement is not refuted by the most obvious example.
- Trivial: no. For P = Q it is trivial (a height-2 prime contains a non-zero prime), which is why `P ≠ Q` is assumed; for distinct P, Q nothing in the definitions forces a common height-1 prime.
- Degenerate objects: a field or a ring of dimension ≤ 1 has no height-2 primes, so the statement is vacuous there. `⊥` (the zero ideal) is prime in a domain and lies in P ⊓ Q, so the conclusion must require `p ≠ ⊥` (the source says "non-zero prime"); included.

## Conventions (each also in the module docstring)

1. Noetherian domain: `R : Type`, `[CommRing R] [IsDomain R] [IsNoetherianRing R]`.
2. Height: `Ideal.height` (Krull height in `ℕ∞`); `P.height = 2`.
3. "two height 2 primes": distinct prime ideals P ≠ Q (equivalent in truth to allowing P = Q; see Trivial).
4. "the intersection ... contains a non-zero prime": `∃ p, p.IsPrime ∧ p ≠ ⊥ ∧ p ≤ P ⊓ Q`.

## Findings

HYPOTHESIS (from memory, not verified here): the literature around Heinzer–Rotthaus–Wiegand treats this as "Kaplansky's question" and may contain a negative answer (a Noetherian domain with two height-two primes whose intersection contains no non-zero prime). If so, `main` is a disproof target. The local session should check this before submission.

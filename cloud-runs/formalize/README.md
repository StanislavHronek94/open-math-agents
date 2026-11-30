# Formalize run, 30 Nov 2026 (cloud session)

Files only; nothing here was submitted and no PR was opened. Each `mo-<id>/` holds `mo-<id>.lean`, `elab.txt` (Lean 4.33.1 + Mathlib via formal-conjectures 9097e2f9, plus `tools/lint.py` output), `card.md` (verbatim source, pre-checks, conventions, sha256), `source_row.txt` (dump row) and `taken.txt` (race check at writing time).

## Ready for race check + Codex fidelity review

| id | title | stated claim | notes for review |
|---|---|---|---|
| mo-498350 | skew inequality for convex functions of Gaussian measure | E f(X) ≥ every median of f(X), f convex, X ~ N(0, I_n) | elementary-proof request: the fact is stated; `Integrable` hypothesis (non-integrable case is +∞) |
| mo-89413 | convexity of Jacobi's θ₄(q) | θ convex on [0,1) | elementary-proof request; domain [0,1) since the series diverges at 1 |
| mo-198847 | neighborly family of coins | no 6 unit disks in ℝ³ pairwise touching with disjoint relative interiors | flat-disk reading (source's first definition) |
| mo-418204 | P[aV ≤ Z \| V+Z] = P[aV ≥ Z \| V+Z] a.s. iff V ~ N(0,1/a) | the iff | author doubts the *only if*; possible disproof target |
| mo-402548 | intersection of two height 2 primes (Kaplansky) | ∃ nonzero prime ⊆ P ∩ Q | quoted question; HYPOTHESIS that literature answers it negatively — check |
| mo-320096 | is each Choquet topological group strong Choquet? (Banakh) | yes | games encoded with explicit strategies + legality clause |
| mo-485305 | dense injective curves in the plane | complements of two continuous injective dense curves are homeomorphic | r = 0 case (strongest); only question 1 |
| mo-47105 | nonexpansive multi-valued maps in ℓ² | fixed point exists | license 3.0 vs 2.5 to confirm (2010 post) |
| mo-67402 | torsion in pro-p groups | ∃ f.g. pro-p G with torsion in G/cl⟨T⟩ | only question 2 (asked "anyway") |
| mo-489923 | periodic groups with Haagerup property | ∃ infinite f.g. finite-exponent group with a proper CND function | `Infinite G` added (finite groups are trivial examples); only question 1 |
| mo-512153 | continuous homomorphisms ℝ → Diff(M) | a jointly continuous one-parameter group of smooth maps of a compact manifold is jointly smooth | likely Bochner–Montgomery (known); boundaryless reading |
| mo-322332 | planar arc on an embedded sphere (Kuperberg) | every topologically embedded S² in ℝ³ contains a planar arc | only Question 1 |
| mo-474516 | homological criterion for finite generation | if H₁(G; M) is f.g. for every f.g. ℤ[G]-module M then G is f.g. | uses `groupHomology (Rep.of ρ) 1` |
| mo-133791 | S ∩ R_I finitely generated? (Kedlaya) | for a noetherian domain R, prime I, f.g. S ⊆ Frac R: S ∩ R_I is a f.g. R-algebra | first of three chained questions; possibly a disproof target |
| mo-359854 | approximate identities: a converse | if K_λ*f → g in L² (K positive, ∫K = 1, convolutions absolutely convergent) then f = g a.e. | L² distance written with `∫⁻` to avoid Lean's junk value |
| mo-39048 | extensions of A+ by G ≤ A× split? (Mazurov) | every extension of the additive group of a division ring by a multiplicative subgroup, acting by multiplication, splits | left-multiplication reading; license 3.0 vs 2.5 to confirm |

Fifteen of the rows above (all except mo-498350) were re-checked at 11:07 UTC: no upstream PR title (`final_taken_recheck.txt`). Two finished items were taken within 25 minutes of being written, so submit soon and re-check each id right before submitting.

## Not to submit

- mo-498350: finished at 10:34 UTC, upstream PR #150106 opened at 10:56 UTC (`mo-498350/taken.txt`). Its row in the table above is kept for the record only.
- mo-271482 (Hölder graph not σ-finite): finished at 10:32 UTC, but upstream PR #149562 with that title opened at 10:38 UTC (`mo-271482/taken.txt`).
- mo-114714: the stated conjecture fails numerically (`mo-114714/note.md`); no statement.

## How "taken" was decided

`pr_title_ids.json` holds every `mo-<id>` in an upstream PR title as of ~10:30 UTC (11,932 ids, made by `pr_title_harvest.py` from the GitHub search API). Per item, `tools/taken2.sh` (title search) and `tools/raw.sh` (upstream `statements/` file) were run at writing time. The per-id counts in `taken_checks.txt` came from an earlier search that also matched PR bodies, so they over-count. `status.md` uses the title-based set.

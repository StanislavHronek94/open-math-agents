# mo-320096: Is each Choquet topological group strong Choquet?

- Source: https://mathoverflow.net/questions/320096, Taras Banakh, 2019-01-04, score 7, 0 answers (dump row: `source_row.txt`). License CC BY-SA 4.0.
- File: `mo-320096.lean`, sha256 `6df521539929c9f5b06d603297296c498d8b55c7f7f7b8bc807a0d54a6812be0`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-320096); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 1,005 chars, not cut)

> A topological space $X$ is called (strong) Choquet if the player II has a winning strategy in the (strong) Choquet game.
>
> It is known that a metrizable space $X$ is
>
> $\bullet$ Choquet if and only if it contains a dense complete-metrizable subspace;
>
> $\bullet$ strong Choquet if and only if it is complete-metrizable.
>
> Since a topological group is complete-metrizable if and only if it contains a dense complete-metrizable subspace, we obtain the following characterization.
>
> Theorem. A metrizable topological group is Choquet if and only if it is strong Choquet.
>
> Corollary. A cosmic topological group is Choquet if and only if it is strong Choquet.
>
> Let us recall that a regular topological space is cosmic if it has a countable network of the topology. It is easy to show that a topological group is second-countable if it is cosmic and Baire. That is why Corollary follows from Theorem.
>
> Theorem and Corollary suggest the following intriguing
>
> Problem. Is each Choquet topological group strong Choquet?

## Pre-checks

- Definite claim: *Problem. Is each Choquet topological group strong Choquet?* (yes/no). Stated as the affirmative answer; a disproof would be a Choquet topological group that is not strong Choquet.
- Printed slip: no computable data; not applicable.
- Trivial: no (posed as an open problem; the metrizable case already uses the Oxtoby/Choquet characterisations).
- Degenerate objects: a group is never empty. A strategy could "win" by answering with an illegal move (e.g. ∅) that leaves I without a legal reply; the statement blocks this with the separate legality clause (a) in the docstring. A strategy that answers the whole space U n is legal, so legality is not too strong.

## Conventions (each also in the module docstring)

1. Topological group: `[Group G] [TopologicalSpace G] [IsTopologicalGroup G]`, `G : Type`, no separation axiom. Justification: the source states none. Passing to G/cl{1} changes nothing: open sets of G are unions of cosets of cl{1}, so plays and strategies correspond. So the Hausdorff reading is equivalent.
2. Choquet game: I plays non-empty open U n with U (n+1) ⊆ V n; II plays non-empty open V n ⊆ U n; II wins iff ⋂ V n ≠ ∅. This is the standard Choquet game (as in Kechris, *Classical Descriptive Set Theory*; section number not checked here).
3. Strong Choquet game: I plays (x n, U n) with U n open, x n ∈ U n, U (n+1) ⊆ V n; II plays open V n with x n ∈ V n ⊆ U n; II wins iff ⋂ V n ≠ ∅ (standard strong Choquet game, same reference).
4. Strategy of II: a function of the list of I's moves so far (II's own moves are determined by the strategy, so this loses nothing). *Winning* = (a) legal answer to every legal partial play, and (b) every infinite legal play has non-empty ⋂ V n.

## Findings

None.

# mo-287867: Variety of locally residually nilpotent groups

- Source: https://mathoverflow.net/questions/287867, Giles Gardam, 2017-12-06, score 4, 1 answer(s) (dump row: `source_row.txt`). License CC BY-SA 3.0 (per the dump's meta, post before 2018-05-02).
- File: `mo-287867.lean`, sha256 `0d10a3aa98f7f17fd9cbe5506db50df0fb7216742e6f243266696ddc558ae52f`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`). A first draft used the deprecated `lowerCentralSeries G k`, which failed to elaborate in this Mathlib; replaced by `Subgroup.lowerCentralSeries ⊤ k` before the saved run.
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-287867); absent from the PR-title set as refreshed at 11:24 UTC.

## Verbatim source (whole body, 666 chars, not cut)

> Does there exist a variety of groups in which all finitely generated groups are residually nilpotent, and which contains some finitely generated group that is not nilpotent? That is, can a variety be locally residually nilpotent but not locally nilpotent?
> 
> Note that a consequence of Theorem 4.5 of [Traustason, Gunnar. Milnor groups and (virtual) nilpotence. J. Group Theory 8 (2005), no. 2, 203–221. MR2126730] is that no such variety can be metabelian (since the varieties $\mathcal{A}_p \mathcal{A}$ and $\mathcal{A} \mathcal{A}_p$ contain finite non-nilpotent groups). It appears the difficulty is that residual nilpotence does not pass to quotients in general.

## Pre-checks

- Definite claim: *Does there exist a variety of groups in which all finitely generated groups are residually nilpotent, and which contains some finitely generated group that is not nilpotent?* (yes/no existence). Stated as the affirmative answer.
- Printed slip: no computable data; not applicable.
- Trivial: no. The source notes that metabelian varieties cannot work and that residual nilpotence does not pass to quotients.
- Degenerate objects: the trivial variety (W = everything) fails the second clause; the variety of all groups fails the first (finite non-nilpotent groups such as S₃ are not residually nilpotent). So neither extreme satisfies the existential trivially.

## Conventions (each also in the module docstring)

1. Variety = groups satisfying a set of laws `W : Set (FreeGroup ℕ)` (Birkhoff: every variety is defined by laws in countably many variables). G satisfies w iff every `φ : FreeGroup ℕ →* G` has `φ w = 1`.
2. Groups in `Type`; enough because finitely generated groups are countable.
3. Finitely generated = `Group.FG G`.
4. Residually nilpotent = `⨅ k, Subgroup.lowerCentralSeries (⊤ : Subgroup G) k = ⊥`.
5. Not nilpotent = `¬ Group.IsNilpotent G`.

## Findings

None. The post has one answer, which the local session should read (it may settle the question either way).

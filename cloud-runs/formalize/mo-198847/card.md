# mo-198847: Neighborly family of coins

- Source: https://mathoverflow.net/questions/198847, Hao Chen, 2015-03-02, score 9, 0 answers (dump row: `source_row.txt`). License CC BY-SA 3.0.
- File: `mo-198847.lean`, sha256 `a599f00c927ec147649875b80cf7051214537012eeb7eae52bdc169a9dbc9067`.
- Elaboration + lint: `elab.txt` (only message: the `sorry` warning; lint `ok: true`).
- Taken check: `taken.txt` (raw upstream 404, no PR title with mo-198847); absent from `../pr_title_ids.json`.

## Verbatim source (whole body, 736 chars, not cut)

> Here is a puzzle:
>
> Find 5 identical coins. Can you arrange them so that every coin is touching every other coin?
>
> The solution is here. The hint is: use the third dimension.
>
> My questions are based on this puzzle.
>
> • Can you prove that six coins can not be arranged to pairwisely touch each other?
>
> • How much coins can be arranged to pairwisely touch each other in dimension $n$?
>
> Here, "coins" in higher dimensions refer to $2$-dimensional unit disks (or unit $k$-balls for your favorite $k<n$), but the relative interiors of the disks / balls are disjoint.
>
> Here, "coins" may refer to "thin" unit disks, i.e. $B_1^2\times B_\epsilon^{n-2}$ for $\epsilon$ arbitrarily small, or $B_1^k\times B_\epsilon^{n-k}$ for your favorite $k<n$.

## Pre-checks

- Definite claim: *Can you prove that six coins can not be arranged to pairwisely touch each other?* (asked in the setting of the puzzle: identical coins, third dimension). The second bullet ("How much coins ... in dimension n?") is open-ended and not stated.
- Printed slip: no computable small cases in the source; a numerical search for six touching disks is a nonconvex optimisation that was not run (not cheap). Not checked.
- Trivial: no.
- Degenerate objects: coincident or crossing coins would trivially "touch"; they are excluded by the source's own condition that relative interiors are disjoint, which the statement includes. A coin is never empty or degenerate (orthonormal u, v force a genuine unit disk).

## Conventions (each also in the module docstring)

1. Space: `EuclideanSpace ℝ (Fin 3)` (the puzzle's "third dimension"; the source's first bullet is about the puzzle, not general n).
2. Coin = closed unit 2-disk `{c + a•u + b•v | a² + b² ≤ 1}` with `‖u‖ = ‖v‖ = 1`, `⟪u, v⟫ = 0`; relative interior = same with `a² + b² < 1`. This is the source's first definition ("2-dimensional unit disks ... relative interiors ... disjoint"). The alternative "thin coin" reading (B²₁ × B^{n−2}_ε for ε arbitrarily small) is offered by the source as a variant and is not what is stated.
3. Touch = the closed disks meet; required for every pair i ≠ j, together with disjoint relative interiors.
4. "six coins can not be arranged" = there is no such family indexed by `Fin 6` (a family of more than six would contain one of six, so this is the same as "at most five").

## Findings

None.

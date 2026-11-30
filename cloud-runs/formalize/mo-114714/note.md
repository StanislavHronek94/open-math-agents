# mo-114714: no statement (the stated conjecture fails numerically)

Source: https://mathoverflow.net/questions/114714 (Agno, 2012; CC BY-SA 3.0). Dump row saved verbatim in `source_row.txt` (body cut at 1,200 chars by the dump; this item only uses its first conjecture, which is fully inside the cut).

Taken check (30 Nov 2026, ~10:05 UTC): `raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/mo-114714.lean` returned 404; GitHub search `repo:lefttosolve2/open-math-agents is:pr "mo-114714"` returned 0.

Claim (verbatim): *I would like to conjecture that: $$|\zeta(s) - \dfrac{1}{\zeta(1-s)}|$$ only has zeros in the critical strip on the line $\Re(s)=\frac12$*

Pre-check (printed slip / false claim): `z114714.py` counts zeros of f(s) = ζ(s)ζ(1−s) − 1 (equivalent to the source's function vanishing, at points where ζ(1−s) ≠ 0) in rectangles σ ∈ [0.02, 0.49], height 2, by the argument principle. Output `winding.out.txt`: winding 0 on t ∈ [28.01, 30.01] and [32.01, 34.01], winding 1 on [30.01, 32.01]. `z2.py` (mpmath, 30 digits) then finds the root

    s ≈ 0.160622432840695 + 31.699222084299394 i
    ζ(s) ≈ 1.31586 + 0.02117 i,  ζ(1−s) ≈ 0.75976 − 0.01223 i (non-zero)
    ζ(s) − 1/ζ(1−s) ≈ −5.9e−31 i

(`z2.out.txt`). Re s ≈ 0.1606 ≠ 1/2, inside the critical strip. By the symmetries s ↦ 1−s and s ↦ s̄, also 1−s, s̄, 1−s̄ are zeros.

HYPOTHESIS (numerical, not certified): the first conjecture of the question is false. Verdict: no statement written (the task rules say a claim that fails on computed cases gets a note, not a statement). A faithful statement of it would be a disproof target that needs certified evaluation of ζ near 0.16 + 31.7i, which Mathlib cannot do today.

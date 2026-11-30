# R2.H1 attempt log (cloud session, 30 Nov 2026)

Goal: for n = fib(2k)+fib(2k+2), m = fib(2k+1), k ≠ 1: if 3 ∤ |Gal| then
t^6 − 6000n²t² − 36000n²mt − 10000n⁴ has a rational root.

## Plan (written before starting)
A. Polynomial identity. With e1 = e2 = e4 = 0 (elementary symmetric functions of the 5 roots), θ = pentagon sum
   x0x1+x1x2+x2x3+x3x4+x4x0 and δ = product of root differences, expect
   θ^6 − 25·e3·e5·θ² − c·δ·θ − e3⁴ = 0 (c = ±1), by a weight count (general in e3, e5).
   Lean route: substitute x4 = −(x0+x1+x2+x3), find cofactors A2, A4 with F = A2·e2 + A4·e4 by linear algebra
   (Python), then `linear_combination`.
B. Group theory by `decide` on Perm (Fin 5): relabel the roots so an element of order 5 acts as i ↦ i+1; then
   every even h in the image with no order-3 word in (rot, h) is i ↦ h0 ± i, so the pentagon sum is fixed.
C. Plumbing: permutation representation, θ fixed ⟹ rational, push the identity down to ℚ.
Kill tests: (1) the cofactor identity compiles in Lean in reasonable time; (2) `decide` over Perm (Fin 5) works.

## Log
- Kill test 1 PASSED. Linear algebra (Python/SymPy, `cofA.py`, `solveA.py`, `genA.py`): with x4 = −(x0+..+x3),
  F = θ^6 − 25·e3·e5·θ² − δ·θ − e3⁴ lies in (e2, e4) with integer cofactors (335 terms), sign c = +1 for
  δ = ∏_{i<j}(x_i − x_j); c = −1 is inconsistent. Lean: `pent_id` (W/P1.lean) compiles in 66 s via
  `linear_combination`.
- Kill test 2 PASSED. `decide +kernel` on Perm (Fin 5), 11 s total (W/P2.lean):
  `d5_dec`: an even h such that none of h, rot·h, …, rot⁴·h has order 3 is i ↦ h0 ± i;
  `conj_dec`: every element of order 5 is conjugate to rot = finRotate 5.
  (Python check first: the 5 words cover all 50 even non-dihedral h.)
- Next: plumbing (permutation representation with relabelled roots, θ fixed ⟹ rational, Vieta from 5 evaluations).
- Plumbing done on the first pass with only small fixes (instance mismatch on `SplittingField` when taking
  `five_roots` directly: restating `hr`/`hP` with explicit types fixed it; `ring` does not work in `Fin 5`,
  used `decide` for `a - (i+1) + 1 = a - i`).
  Files: W/P3.lean (`vieta` from evaluations at 0, ±1, ±2; `perm_rep`), W/P4.lean (`pent_affine`,
  `resolvent_root`).
- RESULT (16:22 Prague): **R2.H1 PROVED.** `resolvent_root` and the step file
  `notes/oeis-a135064-wip/oeis-a135064.R2.H1.lean` (`theorem OMA.solution : OMA.R_oeis_a135064_R2.H1`) compile
  against the R2 module; `#print axioms OMA.solution` = [propext, Classical.choice, Quot.sound].
  SHA-256 `9390d78a7cc75ea8cdc7a94400d07eb0d3ca9fae09337e0436b1a396c76f44b6`, 18766 bytes.
  `tools/check.sh` not run on it (the linter refuses a step before its reduction is merged).
- What remains for the whole theorem: R2.H2 only (the sextic has no rational root for odd-indexed Lucas n ≠ 4).

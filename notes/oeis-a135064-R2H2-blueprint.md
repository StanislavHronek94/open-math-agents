# R2.H2 blueprint (the last open step of oeis-a135064) — state at 16:33 Prague, 30 Nov 2026

Target (`reductions/oeis-a135064.R2.lean`, `H2`): for n = fib(2k)+fib(2k+2), m = fib(2k+1), k ≠ 1, no rational t
satisfies t^6 − 6000n²t² − 36000n²mt − 10000n⁴ = 0.  (n² + 4 = 5m² is `lucas_pell k` in the R2 file.)

Status: NOT proved. One of the three inequality regions of step 4 is proved in Lean as a feasibility sample.
Everything below marked "checked" was verified by exact computer algebra (scripts `h2.py`, `h2b.py`, `h2c.py`),
not in Lean, unless it says Lean.

## Chain of lemmas

1. **Integer root.** A rational root of a monic integer polynomial is an integer z. Then 2 | z and 5 | z
   (z^6 is a multiple of 2000), so z = 10s and  n⁴ + n²(60s² + 36ms) = 100s⁶.
2. **Descent.** n odd is impossible (parity). So n even, m even (n² + 4 = 5m²), n = 2n', m = 2m',
   n'² + 1 = 5m'², hence n' even (mod 4): n = 4a. Then s is even, s = 2b, and
   **(E)  a⁴ + 15a²b² + 9a²bm' = 25b⁶,   4a² + 1 = 5m'²**   (checked by hand; n = 4 is a = b = m' = 1).
3. **Normalisation.** 5 ∤ a and 3 ∤ a (from 4a² + 1 = 5m'² mod 5 and mod 3), gcd(a, m') = 1.
   a² | 25b⁶ gives a | b³; put b³ = a·c. Then a² + 15b² + 9bm' = 25c².
   For a prime p | b (p ≠ 3, 5 follows): α = v_p(a), β = v_p(b), γ = v_p(c) = 3β − α. In
   a² + (15b² + 9bm') = 25c² the bracket has valuation exactly β. If 2α ≠ β then min(2α, β) = 6β − 2α, which forces
   2α = 5β (so γ = β/2); otherwise β = 2α (so γ = 5α). Either way β = 2·min(α, γ). Hence **|b| = g²**, g = gcd(a, |c|).
   Write x = g, a = x·a1, |c| = x·c1 (a1·c1 = x⁴), d = a1 − 5c1, y = a1 + 5c1. Then y² = d² + 20x⁴ and
   5(dy + 15x²)² = 81(x²(y + d)² + 1), which gives 12x²·d·y = Q and so **H(x, d) = 0**, where
   Q = 5d⁴ + 100x⁴d² − 162x²d² − 1620x⁶ + 1125x⁴ − 81,   H = Q² − 144x⁴d²(d² + 20x⁴).
   (Checked on the known solution x = 1, d = −4, y = 6.)  If x = 1 then a = 1, n = 4, k = 1.
4. **No integer point with x ≥ 2.** H is a quartic in u = d² with exactly two real roots (checked for several x).
   With E∓ = 125d² − (45x ∓ 3)² (both ≡ 1 mod 5 for integers), for x ≥ 64 the roots have
   E− ∈ (241, 243) and E+ ∈ (243, 245) (checked numerically up to x = 1000; this is masmt555's claim, note #443703).
   So it suffices to prove, for integers x ≥ 64, d:
   - R1: E− ≤ 241 ⟹ H > 0;   R2: E− ≥ 246 and E+ ≤ 241 ⟹ H < 0;   R3: E+ ≥ 246 ⟹ H > 0.
   Sign patterns after substituting x = 64 + t and expanding in the offset e ≥ 0 (checked):
   - R3 (u = U3 + e): every coefficient is positive. **Proved in Lean**: `notes/oeis-a135064-wip/Q1_region3.lean`
     (`region3`, 15 s, `ring` + `positivity`).
   - R1 (u = U1 − e): coefficients of e⁰, e¹, e², e⁴ positive, e³ negative: needs c3² < 4·c2·c4 (not yet checked).
   - R2 (u = U2a + e, 0 ≤ e ≤ W = (540x − 5)/125): c0, c1 < 0 and c2, c3, c4 > 0, so H is bounded above by the
     chord between the endpoints, both negative.
   For 2 ≤ x ≤ 63: a coarse bound on d (same technique) and `decide`. Exact search for x < 400 finds only (x, d) = (1, ±4).
5. **Assembly.** x = 1 ⟹ a = 1 ⟹ n = 4 ⟹ k = 1 (fib(2k)+fib(2k+2) is 1 at k = 0 and ≥ 11 for k ≥ 2).

## Estimate of what is left (for a session without this cloud credit)

| Part | Nature | Risk | Rough effort |
|---|---|---|---|
| 1–2 integer root, parity, descent | routine divisibility in ℤ | low | 1–2 h |
| 3 valuation argument, |b| = gcd², derive H = 0 | `padicValNat` case analysis, then algebra | medium–high (most error-prone) | 2–4 h |
| 4 regions R1, R2, small x | generated polynomial identities + positivity | medium (R3 already works) | 2–3 h |
| 5 assembly + step file | routine | low | 0.5–1 h |

All of it is elementary; no new idea is needed beyond this page. The step file must import
`OMAReductions.R_oeis_a135064_R2` and prove `OMA.R_oeis_a135064_R2.H2`, so R2 has to be merged first.

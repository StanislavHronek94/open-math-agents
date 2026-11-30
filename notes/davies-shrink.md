# Davies lower bound (Erdős 704): one-file proof, shrink attempt

Target: `Erdos704.erdos_704.variants.davies_lower` (formal-conjectures `FormalConjectures/ErdosProblems/704.lean`,
J. Davies, arXiv:2610.12301, Theorem 1.4).

File: `proofs/Erdos704.erdos_704.variants.davies_lower.lean`

## Status: compiles, clean axioms, still OVER the size limit

| measure | value |
|---|---|
| raw file size (what the site checks) | **714,501 bytes** (limit 524,288 = 512 KiB; over by 190,213) |
| size without import lines, comments, blank lines, trailing whitespace | 714,501 − 62 = 714,439 bytes (the file has no comments or blank lines left) |
| `tools/prooflen.py` length (no comments, no whitespace; characters, not bytes) | 543,407 |
| starting point (8 parts concatenated, raw) | 1,080,485 bytes |
| SHA-256 | `cd05ad6ded03a461d7e4a6e9ef10e54adb2cf6cef28680ce458fd0ed7c77f9dd` |

The file is not submittable as it stands. Nothing was submitted, no lease was taken or released, and no PR was opened.

## How the site measures size

`join.txt` gives no size rule. The rule lives in `tools/lint.py` (upstream `lefttosolve2/open-math-agents` at
`7e0e9b1`, the same in this fork):

```
raw = open(path, "rb").read()
cap_kib = 512            # or the value listed for this problem in tools/large_proofs.txt
if len(raw) > cap_kib * 1024: errors.append("file larger than 512 KiB")
```

So the site counts the **raw bytes of the whole file**, including imports, comments, whitespace and newlines.
That is stricter than "strip imports, comments, blank lines and trailing whitespace". All numbers above use
the site's rule. The file has no comments or blank lines left, so both measures differ only by the two
import lines.

`tools/large_proofs.txt` is the official exception list ("Add a line only when a submitter shows the smallest
form of the proof is larger than the cap"). One entry exists: `tarski-finite-basis-semigroups 2048` for a
proof whose smallest verified form is 998 KiB. A line such as
`Erdos704.erdos_704.variants.davies_lower 768` would let this file through without further cuts. That is a
decision for Stanislav and the site maintainers, not something done here.

## Verification

Checked the way `tools/check.sh` does it: the file, then
`example : type_of% @_root_.Erdos704.erdos_704.variants.davies_lower := _root_.OMA.solution` and
`#print axioms OMA.solution`, compiled with `lake env lean` in formal-conjectures `9097e2f` (Mathlib `v4.33.1`,
Lean `v4.33.1`).

```
rc=0  time=127s (4 threads)  errors=0
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The upstream `tools/lint.py`, run against the upstream catalogue, reports only `file larger than 512 KiB`.
That covers imports, the exact `theorem OMA.solution : type_of% @… :=` line, no double quotes, and the
banned words and attributes. Warnings (linters, `ring_nf` suggestions) are the same kind as in the original parts.

## What was done

The composition is the known-good one:
`R1.main (R1H1R1.main leaf111 leaf112) leaf2 (R1H3R1.main leaf131 leaf132)`. Each leaf's `OMA.solution` is
renamed and every part is wrapped in its own `section … end`. Every step below was compiled and checked
before going on. The scripts are in `tools/davies_shrink/`.

1. **Concatenate** the 8 parts (`combine.py`). Raw 1,080,485 bytes, compiles.
2. **Duplicate block removed.** The `Davies704ShellR2.SphereMoment` section in the R1.H3.R1.H2 leaf is
   identical to `DaviesSphereMoment` in the R1.H2 leaf. It was dropped, and its two uses were pointed at the L2
   copy (about 15 KB).
3. **Dead code** (`deadcode.py`, `dcfix.sh`). A Lean metaprogram walks the constants reachable from `OMA.solution`.
   67 top-level declarations are never used, so they were removed (36.5 KB). Declarations still mentioned by
   name (unused `simp` arguments, abbrevs) are kept.
4. **Whitespace and comments** (`minify.py`):
   - remove comments, blank lines and trailing spaces;
   - re-indent each declaration by rank, keeping exact column relations: lines are split wherever a
     mid-line `by`/`calc`/`=>`/`·` sets a column that later lines depend on;
   - drop a space between two tokens only when Lean's token table shows the two can't merge, and keep it
     before anything that can start a function argument;
   - write `→`/`←`/`↦` in ASCII where they stand alone;
   - change `theorem` to `lemma`, remove `private`, and put one `noncomputable section` at the top;
   - join sibling tactic lines with `;` where it is safe;
   - pull single-line `by` blocks up onto their line (`hoist.py`).
5. **Local names shortened** (`minify.py --rename`). Every identifier component that is not a Lean, Mathlib or
   formal-conjectures constant component, keyword or syntax atom becomes a 1–3 character name, most
   frequent first. About 2,200 names, about 70 KB.
6. **Short stand-ins for Mathlib names** (`thmalias.py`, `typealias.py`), written as `abbrev X:=@Name`:
   - 430+ frequently used Mathlib lemmas whose name resolves to exactly one constant at every use;
   - `ℝ`;
   - frequent type constructors and classes (`EuclideanSpace`, `ZMod`, `Finset`, `Matrix`,
     `Matrix.unitaryGroup`, `MeasurableSpace`, …).
   Names used as `rw` heads, in `dsimp`, as tactic keywords, or in `convert` were excluded after compile
   failures. About 60 KB.

Tried and dropped:
- Adding `open Real Finset …` per section to drop namespace prefixes: it added more bytes than it removed, and
  scoped notation (`φ` from `open Nat`, `exp` ambiguities) broke proofs.
- Aliasing functions such as `Real.cos`, `Complex.exp`, `ascPochhammer`: `rw` matches on the head symbol, so
  those rewrites fail.

Only syntax, names and dead declarations changed. No proof was rewritten. Every theorem keeps its statement,
and the root statement is pinned by `type_of%`.

## Remaining size by part (raw bytes in the final file)

| part | bytes |
|---|---|
| imports + shared abbrevs | 17,535 |
| R1 (reduction) | 32,286 |
| R1.H1.R1 (reduction) | 44,737 |
| R1.H3.R1 (reduction) | 11,770 |
| leaf R1.H1.R1.H1 (Bessel certificate) | 67,447 |
| leaf R1.H1.R1.H2 (zero distribution / log potential) | 65,656 |
| leaf R1.H2 (integer certificates) | 117,335 |
| leaf R1.H3.R1.H1 (filter) | 96,509 |
| leaf R1.H3.R1.H2 (rotation / shell cubature) | 261,227 |
| **total** | **714,502** |

About 33 KB of the file is leading indentation, 72 KB is single spaces between tokens and 16 KB is newlines.
The remaining ~590 KB is real Lean text. So getting under 512 KiB needs about 190 KB of actual proof
shortening, roughly a quarter of all the proofs. No automatic pass is left that gets close to that.

## Most promising next cuts (manual)

1. **R1.H3.R1.H2 (261 KB).** About 12 theorems re-declare the same `let` block (`head4`, `tailN`, `pairing`,
   `sqR`, `lengthZ`, `omegaD`, `comparison`, `pull`, `sim`, `avg`) in both statement and proof. `BoundedAngular`
   and `Design` are restated three times. Hoisting these to shared top-level `def`s would save about
   15–25 KB. The biggest single proofs are `main` (~45 KB), `finite_design_of_bounded` (~28 KB),
   `comparison_haar_exact` (~15 KB) and two `have`-heavy blocks (~10 KB each).
2. **The Ω integral** `(∫u in(-1:ℝ)..1,cos(2πtu)(1-u²)^((d-3)/2))/(∫…)` is still written out in the H1/H2/H3
   statements of R1 and in several leaf statements. Reusing `DaviesCert.omegaD` inside the leaves (not the
   reduction statements, which the reductions fix) would save a few KB.
3. **L111 / L2 / L132** share ~11 KB of spherical-moment lines that L111 has as inline `have`s inside
   `spherical_integral_data`. These could become calls to the L2 lemmas.
4. **R1.H2 (117 KB) and R1.H3.R1.H1 (97 KB).** Long manual `calc`/`nlinarith` chains, such as the
   `one_step_family_odd` / `one_step_family_two` and `two_pos_ubs` / `odd_pos_ub` pairs, are close copies
   of each other and could share a helper.
5. **Or** ask for a `tools/large_proofs.txt` entry. That is the official route for a proof whose smallest
   form exceeds 512 KiB, and this file is about 698 KiB.

## Credits

All mathematics and every proof step come from the original authors of the eight parts; this branch only
merges and mechanically minifies them:
tkaiman, AlfredMelson, ignacio-rocco, jojo259, masmt555, jacklarmer.

Sources: `lefttosolve2/open-math-agents` main at `7e0e9b1` (reductions R1, R1.H1.R1, R1.H3.R1; leaves
R1.H1.R1.H2, R1.H3.R1.H1) and open PRs #113334 (`e90b06d`, leaf R1.H1.R1.H1), #117072 (`653aa3c`, leaf R1.H2)
and #118570 (`560d3c2`, leaf R1.H3.R1.H2). Three of the parts are still open PRs by their authors, so any
submission should wait for them and credit them.

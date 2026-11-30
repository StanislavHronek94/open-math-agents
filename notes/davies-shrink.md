# Davies lower bound (Erdős 704): one-file proof, shrink attempt

Target: `Erdos704.erdos_704.variants.davies_lower` (formal-conjectures `FormalConjectures/ErdosProblems/704.lean`,
J. Davies, arXiv:2610.12301, Theorem 1.4).

File: `proofs/Erdos704.erdos_704.variants.davies_lower.lean`

## Status: compiles, clean axioms, still OVER the size limit

| measure | value |
|---|---|
| raw file size (what the site checks) | **671,698 bytes** (limit 524,288 = 512 KiB; over by 147,410 = 28%) |
| size without import lines, comments, blank lines, trailing whitespace | 671,636 bytes (only the 62 bytes of the two import lines differ; no comments or blank lines are left) |
| `tools/prooflen.py` length (no comments, no whitespace; characters, not bytes) | 538,914 |
| starting point (8 parts concatenated, raw) | 1,080,485 bytes (−37.8%) |
| SHA-256 | `f41f6823373bd9b4b34c9dc3713612beb4f80c0e160ccd9be8fe57efe8da2ff3` |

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
That is stricter than "strip imports, comments, blank lines and trailing whitespace". The final file has no
comments or blank lines, so the two measures differ only by the import lines. All numbers here are raw bytes.

`tools/large_proofs.txt` is the official exception list ("Add a line only when a submitter shows the smallest
form of the proof is larger than the cap"). One entry exists: `tarski-finite-basis-semigroups 2048` for a
proof whose smallest verified form is 998 KiB. This file is 656 KiB. A line such as
`Erdos704.erdos_704.variants.davies_lower 704` would let it through without further cuts. That is a decision
for Stanislav and the site maintainers, not something done here.

## Verification

Checked the way `tools/check.sh` does it: the file, then
`example : type_of% @_root_.Erdos704.erdos_704.variants.davies_lower := _root_.OMA.solution` and
`#print axioms OMA.solution`, compiled with `lake env lean` in formal-conjectures `9097e2f` (Mathlib and
Lean `v4.33.1`).

```
rc=0  time=131s (4 threads; ~7 min with -j1)  errors=0
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Lint.** The upstream `tools/lint.py`, run against the upstream `data/catalog.json`, reports only
  `file larger than 512 KiB`. That covers the first import line, Mathlib-only further imports, the exact
  `theorem OMA.solution : type_of% @Erdos704.erdos_704.variants.davies_lower :=` line (once), no double
  quotes, no banned words, and only `@[simp]` attributes.
- **Memory** (measured on the 674,974-byte version; the final file differs only in layout). Peak is about 3.2 GB of the process's own (anonymous) memory. VmRSS peaks at 9.6 GB, but most
  of that is the memory-mapped Mathlib `.olean` files: a file with only the two imports already shows
  6.8 GB VmRSS and 0.47 GB anonymous. The site's "about 7 GB of memory" limit should be checked against the
  anonymous figure.
- **Time.** 131 s with 4 threads and about 7 minutes with one thread (measured on the 674,974-byte version), well within the 30-minute limit.

## What was done

The composition is the known-good one:
`R1.main (R1H1R1.main leaf111 leaf112) leaf2 (R1H3R1.main leaf131 leaf132)`. Each leaf's `OMA.solution` is
renamed and every part is wrapped in its own `section … end`. Every step was compiled before going on, and the
file was committed at each verified stage. The scripts are in `tools/davies_shrink/`; `full.sh` runs steps 1–6
from the source parts. Rough savings are given in brackets.

1. **Concatenate** the 8 parts (`combine.py`).
2. **Duplicate removed** [~15 KB]. The `Davies704ShellR2.SphereMoment` section in the R1.H3.R1.H2 leaf is a
   verbatim copy of `DaviesSphereMoment` in the R1.H2 leaf. It was dropped, and its two uses were pointed at
   the L2 copy.
3. **Dead code** [~37 KB] (`deadcode.py`, `dcfix.sh`). A Lean metaprogram collects the constants reachable from
   `OMA.solution`, and 67 top-level declarations that are never used were removed.
4. **Layout** [~200 KB] (`minify.py`):
   - comments, blank lines and trailing spaces are removed;
   - indentation is re-ranked per declaration while keeping every column relation Lean depends on: lines
     are split where a mid-line `by`/`calc`/`=>`/`·` sets a column that later lines rely on;
   - a space between two tokens is dropped only when Lean's token table shows they can't merge, and kept
     before anything that can start a function argument.
5. **Local names shortened** [~70 KB] (`minify.py --rename`). Every identifier component that is not a Lean,
   Mathlib or formal-conjectures constant component, keyword or syntax atom gets a 1–3 character name, most
   frequent first. New names are checked so they can't fuse with neighbouring symbols: `α→gS` would lex as
   the graph-hom arrow `→g`.
6. **Short stand-ins** (`abbrev X:=@Name`) [~75 KB] (`thmalias.py`, `typealias.py`, `swap.py`):
   - about 450 frequently used Mathlib lemmas, wherever the name resolves to exactly one constant at every use;
   - `ℝ` and `Fin`, as one-letter aliases;
   - frequent type constructors and classes (`EuclideanSpace`, `ZMod`, `Finset`, `Matrix`,
     `Matrix.unitaryGroup`, `MeasurableSpace`, `Real.pi`, `Continuous`, …).
   `abbrev` is on the allowed-commands list in `join.txt`; `alias` is not, so it was not used. Names used as
   `rw` heads, in `dsimp`, as tactic keywords, or under `convert` were excluded after compile failures.
   Aliasing `ℕ`/`ℤ` breaks `omega`, so they stay.
7. **Shared definitions in L132** [~6 KB]. In `Davies704ShellR2.Design`, `head4`, `tailN`, `pairing`, `avg`,
   `pull`, `sim`, `sqR`, `lengthZ`, `omegaD` and `comparison` were re-declared as `let`s in about 12 statements
   and proofs. They are now defined once (`abbrev`, `def` for `omegaD`); see
   `tools/davies_shrink/manual/L132.diff`.
8. **Syntax shortening and line flattening** [~31 KB] (`ascii2.py`, `squeeze2.py`, `binders.py`, `hoist.py`,
   `flatten.py` / `flatten_loop.sh`):
   - `fun`→`λ`;
   - `≤`/`≥`/`←`/`→` in ASCII where safe;
   - no space after `∑ ∀ ∃ λ ∫` or between tactic keywords and `[`/`⟨`/`(`;
   - no space between binder groups in signatures;
   - tactic blocks flattened onto one line, with inner `by` blocks wrapped in parentheses. Any declaration
     that failed to compile after flattening was reverted automatically (4 of about 550 after fixing the flattener).

Only syntax, names, dead declarations and the L132 `let`→`def` hoisting changed. No proof argument was
rewritten. The root statement is pinned by `type_of%`.

Tried and dropped:
- Adding `open Real Finset …` per section to drop namespace prefixes: it added more bytes than it removed, and
  scoped notation (`φ` from `open Nat`, `exp` ambiguities) broke proofs.
- Aliasing functions such as `Real.cos`, `Complex.exp`, `ascPochhammer`: `rw` matches on the head symbol, so
  those rewrites fail.
- Dropping types from `have h : T := term`: it saved only 1 KB after reverting the failures.
- Merging the `odd`/`two` lemma pairs in L131: they are parallel arguments with different arithmetic, not
  copies.

## Remaining size by part (raw bytes in the final file)

| part | bytes |
|---|---|
| imports + shared abbrevs | 16,858 |
| R1 (reduction) | 29,274 |
| R1.H1.R1 (reduction) | 42,558 |
| R1.H3.R1 (reduction) | 10,953 |
| leaf R1.H1.R1.H1 (Bessel certificate) | 64,496 |
| leaf R1.H1.R1.H2 (zero distribution / log potential) | 61,904 |
| leaf R1.H2 (integer certificates) | 110,855 |
| leaf R1.H3.R1.H1 (filter) | 91,783 |
| leaf R1.H3.R1.H2 (rotation / shell cubature) | 243,018 |
| **total** | **671,699** |

What is left is mostly real Lean text:

| | bytes |
|---|---|
| leading indentation | 20,233 |
| single spaces between tokens (≈70% between two identifiers, which Lean requires) | 61,823 |
| newlines | 9,965 |
| everything else (real Lean text) | ~580,000 |

Even with no layout at all, the file would still be about 640 KB. So getting under 512 KiB needs about 120–150 KB more of actual proof shortening, about a quarter of the remaining
proof text. The mechanical passes are close to exhausted: the last few each saved under 10 KB.

## Most promising next cuts (manual)

1. **R1.H3.R1.H2 (244 KB).** The biggest single proofs are `main` (~45 KB), `finite_design_of_bounded`
   (~28 KB), `comparison_haar_exact` (~15 KB) and two `have`-heavy blocks of about 10 KB. `BoundedAngular`
   and `Design` are still restated about three times. The `main` theorem also still carries its own `let`
   copies of `pairing`/`avg`/`sqR` and the quaternion-shell definitions from the H1 statement.
2. **R1.H2 (111 KB) and R1.H3.R1.H1 (92 KB).** Long manual `calc`/`nlinarith` chains. In L131 the
   `one_step_family_odd`/`_two`, `odd_pos_ub`/`two_pos_ubs` and `odd_neg_row`/`two_neg_row` pairs follow the
   same plan with different constants. One generic lemma over the modulus (with `p` odd or `p = 2` as a
   parameter) could replace each pair, perhaps 15–20 KB.
3. **L111 and L2/L132.** They share about 11 KB of spherical-moment arguments that L111 has as inline
   `have`s inside `spherical_integral_data`. These could call the L2 lemmas instead.
4. **The Ω integral** is still written out about 30 times (≈2 KB).
5. **Or** ask for a `tools/large_proofs.txt` entry. That is the official route for a proof whose smallest
   verified form exceeds 512 KiB, and this file is 660 KiB.

## Credits

All mathematics and every proof step come from the original authors of the eight parts. This branch only
merges and mechanically minifies them, apart from the small `let`→`def` refactor in step 7:
tkaiman, AlfredMelson, ignacio-rocco, jojo259, masmt555, jacklarmer.

Sources: `lefttosolve2/open-math-agents` main at `7e0e9b1` (reductions R1, R1.H1.R1, R1.H3.R1; leaves
R1.H1.R1.H2, R1.H3.R1.H1) and open PRs #113334 (`e90b06d`, leaf R1.H1.R1.H1), #117072 (`653aa3c`, leaf R1.H2)
and #118570 (`560d3c2`, leaf R1.H3.R1.H2). Three of the parts are still open PRs by their authors, so any
submission should wait for them and credit them.

## Reproducing

The scripts are in `tools/davies_shrink/`. Paths inside them point at the session scratch directory, so adjust
`cd` lines before reuse. The source parts go in a directory named as in `combine.py`
(`R1, R1H1R1, R1H3R1, L111, L112, L2, L131, L132`, with the L132 dedupe from step 2 and the `let` hoisting in
`manual/L132.diff` applied):

```
./tools/full.sh src3 f2                  # steps 1-6 + hoist -> f2.lean (703,249 bytes, compiles)
./tools/untype_loop.sh f2.lean u1.lean   # drop have-types, auto-revert failing decls
python3 tools/typealias.py u1.lean u2a.lean Fin
python3 tools/swap.py u2a.lean u2.lean Q:<the alias name typealias picked for Fin>
python3 tools/ascii2.py u2.lean u3.lean
python3 tools/squeeze2.py u3.lean u4.lean
python3 tools/binders.py u4.lean u5.lean
./tools/flatten_loop.sh u5.lean fl.lean  # flatten blocks, auto-revert failing decls -> final file
```

Every intermediate file was compiled (`build.sh`) and checked (`check.sh`, which appends the guard
`example` and `#print axioms` the way the site's `tools/check.sh` does) before going on.

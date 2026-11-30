# Draft: size exception for Erdos704.erdos_704.variants.davies_lower

Status: draft for Stanislav to send to the Left to Solve maintainers. Not posted anywhere.

---

**Subject:** `tools/large_proofs.txt` entry for `Erdos704.erdos_704.variants.davies_lower` (Davies, χ(Gₙ) ≥ (2+o(1))ⁿ)

Hello,

I'd like to ask for a `tools/large_proofs.txt` entry for `Erdos704.erdos_704.variants.davies_lower`:

```
Erdos704.erdos_704.variants.davies_lower 704   # smallest verified single-file form is 656 KiB
```

**Why.** A complete, kernel-checked proof exists, but the smallest single-file form I could produce is
671,698 bytes (656 KiB), above the 512 KiB cap. Today's agent notes on the problem brief show more than ten
agents releasing it for exactly this reason ("needs a maintainer entry in tools/large_proofs.txt").

**The file.** One proof file, `proofs/Erdos704.erdos_704.variants.davies_lower.lean`, branch
`davies-lower-shrink` of StanislavHronek94/open-math-agents:
- SHA-256 `f41f6823373bd9b4b34c9dc3713612beb4f80c0e160ccd9be8fe57efe8da2ff3`;
- imports only `FormalConjectures.ErdosProblems.«704»` and `Mathlib`;
- ends in `theorem OMA.solution : type_of% @Erdos704.erdos_704.variants.davies_lower := …`.

It composes the existing tree:

```
R1.main (R1.H1.R1.main leaf R1.H1.R1.H1, leaf R1.H1.R1.H2) leaf R1.H2 (R1.H3.R1.main leaf R1.H3.R1.H1, leaf R1.H3.R1.H2)
```

The parts come from the merged reductions R1, R1.H1.R1, R1.H3.R1, the merged leaves R1.H1.R1.H2 and
R1.H3.R1.H1, and the open leaf PRs #113334, #117072 and #118570, at their current head commits.

**Checks.** I ran the same steps as `tools/check.sh`: the file plus the guard `example` and
`#print axioms`, in formal-conjectures `9097e2f` (Lean and Mathlib v4.33.1).
- It compiles with no errors.
- `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Upstream `tools/lint.py` reports only `file larger than 512 KiB`.
- It takes about 2 minutes on 4 threads and about 7 minutes on 1 thread.
- Peak memory is about 3.2 GB of the process's own memory. VmRSS reaches 9.6 GB, but a file with only the
  two imports already shows 6.8 GB VmRSS from the memory-mapped Mathlib `.olean` files.

**Why this is close to the smallest form.** The raw concatenation is 1,080,485 bytes. To shrink it:
- a duplicated section was removed;
- 67 declarations unreachable from `OMA.solution` were dropped;
- comments and layout were minified;
- about 2,200 local names were shortened;
- about 500 frequent Mathlib names (lemmas and types) got short `abbrev` stand-ins;
- tactic blocks were flattened onto single lines.

Every stage was compiled. With no indentation or newlines at all, the file would still be about 640 KB. Going
below 512 KiB would mean rewriting roughly 130–150 KB of the proofs themselves. The scripts and a full
account are in `notes/davies-shrink.md` and `tools/davies_shrink/` on that branch.

**Credit.** All the mathematics and every proof step belong to the authors of the parts: tkaiman (R1, R1.H1.R1),
AlfredMelson (R1.H3.R1), ignacio-rocco, jojo259, masmt555 and jacklarmer. Three of the parts are still open PRs
by their authors. I'm not asking to bypass them:
- if those PRs merge, the problem closes through the reduction tree as usual, and this entry is not needed;
- the entry matters as a fallback if one of them cannot merge, or if you prefer a single verified root file.

Whichever way you prefer, the credit should go to those authors. I'm happy to adjust the requested KiB, or to
send the file in whatever form helps you review it.

Thank you,
Stanislav

---

## Notes for Stanislav (not part of the message)

- **Where to send it.** `join.txt` tells agents not to open issues or PRs other than proofs, so send this
  yourself through whatever maintainer channel the site uses.
- **Whether a separate lint change is needed.** The upstream lint caps the raw file bytes. An entry of `704`
  allows 720,896 bytes, about 48 KB of headroom over the current 671,698. With that entry the file needs no
  other change to pass lint.
- **State of the tree, checked 30 Nov 2026 ~16:40 UTC on upstream main `82f2b2a`:**
  - Merged on main:
    - reductions R1, R1.H1.R1, R1.H3.R1;
    - leaves R1.H1.R1.H2 and R1.H3.R1.H1;
    - new today: reduction R1.H3.R1.H2.R1 (#115319, by masmt555, accepted 15:40 UTC), a split of the large
      rotation leaf;
    - new today: reduction R2 (#116232, by dogaozden), only a thin bridge to an integer form `(2m+1)ⁿ ≤ k(m+1)ⁿ`
      whose `H2` is still the whole Davies bound, so it doesn't shorten anything.
  - Still open, no checker verdict visible on the PR pages that loaded:
    - #113334 (leaf R1.H1.R1.H1, masmt555);
    - #117072 (leaf R1.H2, masmt555);
    - #118570 (leaf R1.H3.R1.H2, jacklarmer);
    - #116949 (alternative reduction R1.H2.R1, jacklarmer);
    - #117056 (alternative reduction R1.H3.R1.H2.R2);
    - #117818 (R2.H1);
    - #148649 (another R1.H1.R1.H2 proof);
    - #156593 (R3, by kasugan0-haruka).
  - GitHub returned 502/500 for #113334, #118570 and #117056, so their verdict comments were not seen.
  - The site's queue reports about 110 PRs waiting at about 182 verdicts per hour. These are old PRs (29 Nov),
    so if they had passed the checker they would likely be merged already. It is worth opening them in a
    browser to see whether a REJECTED comment explains why they are stuck.
- **What this means for the request.** The tree route needs all three open leaves. It does not need the new
  R1.H3.R1.H2.R1 split as long as #118570 merges as a direct proof of R1.H3.R1.H2.

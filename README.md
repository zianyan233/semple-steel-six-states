# The six-state Semple–Steel threshold is 19

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25120741.svg)](https://doi.org/10.5281/zenodo.25120741)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.25.0-4B5563)](lean/lean-toolchain)

**Research note.** Every binary phylogenetic tree with $n\ge19$ labelled leaves is uniquely defined by $\lceil(n-3)/5\rceil$ convex characters, each with at most six states. The new upper bound, combined with two known lower bounds, gives **$n_6=19$**.

[Paper PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof in English](paper/proof.md) · [中文概要](paper/proof.zh-CN.md)

## Why 19?

The [Semple–Steel counting bound](https://arxiv.org/html/2606.06905v1#S1) gives the lower bound on the number of characters. At 18 leaves it predicts three, but a tree containing an internal snowflake needs more. See [Huber, Linz, Moulton and Semple, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v31i4p42) and [Li and Long, Proposition 11](https://arxiv.org/html/2606.06905v1#S6).

For larger trees the proof colours internal edges, using each colour at most five times. Deleting a colour gives at most six states. A common-intersection invariant forces every competing tree, even a nonbinary one, to realize the same labelled tree. A finite induction handles 19–23 leaves. Thereafter a matching of five suitable edges lets us remove five leaves and then lift a solution using one additional colour.

## What was checked

- [Definition.lean](lean/Definition.lean): `SempleSix.upper_six` states the upper bound using convexity and label-preserving isomorphism. The two existing lower bounds are cited, not added as Lean axioms.
- [DPTable.lean](lean/DPTable.lean) and [DPBases.lean](lean/DPBases.lean): 30 profiles and 145 split cases cover the five base sizes by structural induction. [Upper.lean](lean/Upper.lean) handles all larger sizes.
- [Kernel log](verification/lean-check.txt): 27 Lean modules, exit 0. The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
- [Independent Python replay](verification/replay.py): exact checks on 206,993 tree shapes. The five compressed certificates are read directly with Python's standard library. The Lean proof does not depend on these files.

## Reproduce

With elan, Bash and Python 3.10 or newer, run from the repository root:

```bash
(cd lean && lake update && lake exe cache get)
bash verification/verify.sh lean
```

With an existing Mathlib checkout at the [pinned revision](lean/lakefile.toml), run `bash verification/verify.sh /path/to/prebuilt/mathlib4`. The script compiles the Lean sources into a fresh temporary directory, checks the axiom reports and runs the independent Python checks. Set `LEAN_ONLY=1` to skip the finite checks.

[Machine-readable result](RESULT.json) · [File checksums](SHA256SUMS)

The mathematical exploration, proof drafting and formalization were AI-assisted. This note has not been peer reviewed and makes no claim of priority.

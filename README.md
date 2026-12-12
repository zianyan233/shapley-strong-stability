# Strong Nash stability under Shapley sharing: a parsimonious classification

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25134905.svg)](https://doi.org/10.5281/zenodo.25134905)

**Yuanhongde Wang** · [Paper (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Formal bijection](lean/Parse.lean#L93) · [Validation](AUDIT.md)

A group can abandon its blocks, reorganize, or enter other groups without consent. Is there a partition that resists all such moves when payoffs are the Shapley values of the current subgames? This is the free-exit, free-entry stability notion in [Derya, IJCAI 2026, Definition 7](https://ijcai.org/proceedings/2026/0060.pdf#page=3). We study the [computational tractability question in §6](https://ijcai.org/proceedings/2026/0060.pdf#page=7).

## Results

For games represented by a symmetric signed integer matrix $w$ with zero diagonal, let $v(S)$ be the sum of $w_{ij}$ over **ordered** pairs in $S$. Then a player earns the sum of its own row over its block. Rank two means that interactions involve at most two players, not that the matrix has linear-algebraic rank two. Already in this compact class:

| Task | Complexity |
| --- | --- |
| Does any stable partition exist? | $\Sigma_2^P$-complete |
| Is this partition stable? | coNP-complete, even for singletons and pairs |
| How many stable partitions are there? | #·coNP-complete under parsimonious reductions |

The lower bounds use at most eight distinct off-diagonal weights of quadratic magnitude. The counting reduction preserves **partitions**, not arbitrary names of blocks: for a 3-CNF formula, each assignment to its first group of variables that has no satisfying extension yields exactly one stable partition, and conversely.

The key distinction from the core is that an agent can profit by entering an existing coalition even when this harms its members. In the [eight-player example](verification/core_example.json), one partition resists every standalone coalition. A single entrant can nevertheless improve from 7 to 8 while reducing two other payments from 12 to 10. No strongly stable partition exists in that game.

There is also a polynomial-time construction on signed graphs in which simple cycles containing exactly one negative edge are pairwise vertex-disjoint. It uses a [path certificate](lean/Certificate.lean#L101) that works on arbitrary symmetric matrices.

**Scope.** This is the decision, verification and counting classification for compact pairwise inputs. It gives lower bounds for representations encoding this family in polynomial time. For explicit worth tables, verification is instead polynomial in the table length and existence is in NP. We do not classify every encoding, or treat the separate dynamics and constrained-system questions.

## Reproduce

Use Python 3.10 or later (standard library), Lean 4.33.1 and the Mathlib revision in [the lockfile](lean/lake-manifest.json). From this directory, in a shell with Lean and Lake installed:

```sh
cd lean
lake exe cache get $(awk '/^import Mathlib/ {print $2}' *.lean | sort -u)
lake build Hedonic
lake env python3 -B ../verification/replay.py
```

The [replay](verification/replay.py) recompiles all 13 modules in a temporary directory with warnings as errors, checks 38 named dependency reports against the three standard axioms, and requires byte-identical output from four independent exact test scripts. See the [build log](verification/build.log) and [replay transcript](verification/replay.txt).

To run only the finite tests from the repository root, in Bash:

```bash
set -eo pipefail
for test in reduction count_audit signed core_example; do
  python3 -B "verification/$test.py" | diff -u "verification/$test.json" -
done
```

This is a research preprint, not a peer-reviewed article. [Audit and literature notes](AUDIT.md) distinguish the machine-checked reduction from complexity arguments and finite tests. Source files and the manuscript are provided under the [MIT license](LICENSE).

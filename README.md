# Contacts among 2d+3 separated points in R^d

Fernando Moreno Ruiz, 23 December 2026. The paper is `paper.tex` (and `paper.pdf`, 11 pages). It is self-contained.

## Result

f_d(n) is the largest number of pairs at distance exactly 1 among n points of R^d with all distances at least 1 (Erdős Problem #1084).

**Theorem.** For every d ≥ 10,

- f_d(2d+3) = 2d² + d + 1 if d is not of the form 4m(m+1);
- f_d(2d+3) = 2d² + d + 3 if d = 4m(m+1), that is, d = 24, 48, 80, …

Any 2d+3 such points with at most 4d+2 pairs at distance greater than 1 contain a regular cross-polytope of edge 1. The lower bounds hold for every d ≥ 5.

Lean 4.36.0 checked all three parts of the manuscript's Theorem 1. GitHub Actions audited 233 declarations at `a6304c6` with only the standard axioms. [Formalization status](lean/README.md) · [CI run 51907899376](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51907899376) · [Local Palomar candidate](lean/README-PALOMAR.md)

The manuscript gives a partial result for Erdős Problem #1084 by treating `n = 2d + 3`. The original question about fixed `d ≥ 3` as `n → ∞` remains open.

**Earlier work.**
- n ≤ 2d: working report at https://erdosproblemaday.com/report/1084.
- n = 2d+1: Bitmatico (submission bocyq7, doi:10.5281/zenodo.25554525) and backlands420 (submission vxu4nb).
- n = 2d+2: backlands420, https://github.com/backlands420/erdos-1084-near-cross-polytope.

The method is that of backlands420. The paper restates and proves every lemma it uses, and marks which ones are theirs.

## If you have one session

1. Read §2, half a page: the plan of the proof.
2. Check **Lemma 9** (nesting of central blocks) and **Lemma 6(v)** (edge count). These are the new steps of the upper bound.
3. Check the example d = 15 in §8 by hand. All its coordinates are rational multiples of 1/√2.
4. Run `./run_checks.sh`.

## Status of each claim

| Claim | Status | Where |
|---|---|---|
| Lower bound, d ≥ 5 | proved by hand | §3 |
| Upper bound, d ≥ 22 | proved by hand | §4–7 |
| Upper bound, 10 ≤ d ≤ 21 | proved, with one finite check in integers | §7, Table 1, `code/bounds.py` |
| Equality for 5 ≤ d ≤ 9 | conjecture | §9 |
| d = 4: f_4(11) ≥ 37 | explicit set, found by the second referee | `referee/second/d4_n11.py` |
| General formula for 2d+j points, j ≥ 4 | conjecture | §9 |
| Annealing in E8 | evidence only | `code/anneal.c` |

## Reproducing

```
./run_checks.sh
```

It takes about 15 seconds and needs `python3` (standard library only) and a C compiler. It writes to `out/`, compares with `logs/`, and ends with `ALL CHECKS PASSED`.

| Step | What it does | Used by the proof |
|---|---|---|
| `bounds` | the finite check for 10 ≤ d ≤ 21, repeated up to d = 400 | yes, for 10 ≤ d ≤ 21 |
| `bounds_example` | the numbers of the example d = 15 | no |
| `bounds_controls` | inputs for which the check must fail, such as d = 9, or 2d+4 points | no |
| `construction` | the 2d+3 points for 5 ≤ d ≤ 60; contacts as polynomial identities, noncontacts by rational intervals | no |
| `construction_controls` | altered constructions that must be rejected | no |
| `count_test` | exact test of Lemma 6 on 232,166 cases from lattice point sets | no |
| `anneal_evidence` | annealing in E8 for 17 to 20 points | no |

`referee/` holds the programs of the two referees, both separate AI agents. The proof does not use them.

## Disclosure

The manuscript, its proofs and programs, and the referee reports were produced by AI agents (Claude, Anthropic, in Claude Code). No human has checked the mathematics or the computations by hand. The note is not peer-reviewed. [Lean formalization and attribution](lean/README.md)

The manuscript and this README are CC BY 4.0. The repository's original code is MIT. Reused Formal Conjectures material retains its Apache-2.0 license. [LICENSE](LICENSE) · [NOTICE](NOTICE)

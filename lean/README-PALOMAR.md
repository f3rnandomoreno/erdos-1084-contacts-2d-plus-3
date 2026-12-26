# Palomar preflight draft for Erdős Problem #1084

This candidate formalizes Theorem 1(i)–(iii) of Fernando Moreno Ruiz’s *Contacts among 2d+3 separated points in R^d*. It treats sets of size `n = 2d + 3`. The fixed-dimension asymptotic question in Erdős Problem #1084 remains open. [Manuscript at `a6304c6`](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/blob/a6304c629f2fa88a7f094f50463fd487a35628aa/paper.pdf) · [Theorem 1 in the TeX source](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/blob/a6304c629f2fa88a7f094f50463fd487a35628aa/paper.tex#L56-L65) · [Erdős Problem #1084](https://www.erdosproblems.com/1084)

## Statements and proofs

The declarations below are in namespace `PalomarErdos1084`. A set is unit-separated when every two distinct points have distance at least one. The function `f d n` is the supremum of the number of unordered pairs at distance exactly one among unit-separated `n`-point sets in Euclidean `d`-space. `expectedContacts d` is `2d² + d + 3` when `d = 4m(m+1)` for some natural number `m`, and `2d² + d + 1` otherwise. [Challenge](Challenge.lean) · [Solution](Solution.lean)

| Manuscript | Lean declaration | Claim |
| --- | --- | --- |
| Theorem 1(i) | `theorem1_i` | If `d ≥ 10`, a unit-separated set of `2d + 3` points with at most `4d + 2` unordered pairs at distance greater than one contains a regular cross-polytope of edge length one. Lean expresses containment with the signed vertices on `d` orthonormal axes, at radius `1/√2` from a common center. |
| Theorem 1(ii) | `theorem1_ii` | If `d ≥ 10`, `f d (2 * d + 3) = expectedContacts d` over all unit-separated sets of that size. |
| Theorem 1(iii) | `theorem1_iii` | If `d ≥ 5`, `expectedContacts d ≤ f d (2 * d + 3)`. This gives the lower bound in dimensions 5 through 9. |

`Challenge` imports only `Mathlib` and contains the three intentional theorem proof placeholders. `Solution` imports `Erdos1084.NonexceptionalLowerBound`. The modules are checked in separate Lean environments and use identical definitions and theorem signatures. The Solution proofs apply the three existing theorems directly, expanding `structuralGoal`, `equalityGoal`, and `lowerGoal` into explicit statements. The comparator configuration lists the three theorems and eight definitions. [Comparator configuration](comparator.json) · [Proof development at `a6304c6`](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/tree/a6304c629f2fa88a7f094f50463fd487a35628aa/lean) · [Formalization history](README.md)

## Pinned Formal Conjectures definitions

The source for the three claims is the manuscript. Formal Conjectures at commit `685248b9d6c7d694d8f07fa39723ebd7d4c32768` supplies the extremal function and the following definitions or notation used in its expression.

- `Erdos1084.f`, the supremum defining the extremal function. [ErdosProblems/1084.lean](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjectures/ErdosProblems/1084.lean#L41-L47)
- `ℝ^ d`, notation for `EuclideanSpace ℝ (Fin d)`. [Euclidean.lean](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjecturesForMathlib/Geometry/Euclidean.lean#L22)
- `Metric.IsSeparated'`, the pairwise separation predicate using extended distance. [MetricSeparated.lean](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjecturesForMathlib/Topology/MetricSpace/MetricSeparated.lean#L27-L38)
- `unitDistNum`, the unordered unit-distance pair count. [Metric.lean](https://github.com/google-deepmind/formal-conjectures/blob/685248b9d6c7d694d8f07fa39723ebd7d4c32768/FormalConjecturesForMathlib/Geometry/Metric.lean#L31-L35)

The Lean bridge puts the pinned source excerpts in a local namespace so it can use the proof development’s Mathlib pin. It proves that separation using `dist` is equivalent at threshold one to separation using `edist`, that the two contact counts are definitionally equal, and that the candidate and original proof development’s `f` agree with the snapshot supremum for all `d` and `n`. The original contact-count adaptation also cites an earlier Formal Conjectures revision. [Lean bridge](FormalConjecturesAlignment.lean) · [Original `unitDistNum` citation](https://github.com/google-deepmind/formal-conjectures/blob/15bd5c6c7ce128f62e04c2862108ca4358e4c0e3/FormalConjecturesForMathlib/Geometry/Metric.lean)

## Local checks and pending verification

- Local checks used Lean 4.36.0 and existing build artifacts. The separately elaborated interfaces matched for all eight definitions and three theorems. Only the three Challenge theorems depended on `sorryAx`. The Solution declarations and the 233 declarations listed in `Audit.lean` used only `propext`, `Classical.choice`, and `Quot.sound` where axioms were needed. The bridge compiled locally, and a cached-artifact check confirmed that the original proof development’s `f` equals the expression from the pinned upstream source. [Toolchain](lean-toolchain) · [Mathlib and dependency pins](lake-manifest.json) · [Audit](Audit.lean)
- The metadata declares `v0.4`. Its zero `sorry` counts cover the proof development, with the three intentional Challenge placeholders excluded. The original code is MIT. `paper.tex`, `paper.pdf`, and the repository-root `README.md` retain CC BY 4.0. Reused Formal Conjectures material retains Apache-2.0 and the upstream copyright notices. [Metadata](formalization.yaml) · [MIT license](../LICENSE) · [Notice](../NOTICE) · [Apache-2.0 license](LICENSE-APACHE-2.0)
- The GitHub Actions workflow (branch push or manual dispatch) points to Palomar’s official mechanical verifier at `b3d78093e93301e243d36678236afbfa3bced66a` and selects the `lean` project. The official run on this candidate, including Comparator and independent-kernel replay, remains pending. Editorial review, human peer review, and any separate registration also remain pending. [Local workflow](../.github/workflows/palomar-preflight.yml) · [Pinned Palomar workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/b3d78093e93301e243d36678236afbfa3bced66a/.github/workflows/submission.yml)

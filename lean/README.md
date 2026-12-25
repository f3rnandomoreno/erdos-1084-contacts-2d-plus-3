# Erdős 1084 formalization — work in progress, not a certified solution

This branch prepares Theorem 1 of the existing manuscript (23 Dec 2026) for eventual independent Lean verification. It is not a Palomar submission yet. The general Erdős problem stays open. The original paper is externally reviewed by Erdős Problem a Day: https://erdosproblemaday.com/submission/y6g8x8. The original proof is not yet a full Lean proof.

## Initial milestone

- `Erdos1084/Arithmetic.lean`: proposed kernel-checked replacement of the only finite certificate used in the paper, and the large-d edge-count arithmetic. These arithmetic results passed CI at commit `328cb91e64dd07761b2ec4575d89c780f6b672c8` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51794166591)), with only standard axioms, and depend on the geometric reduction proved separately in the manuscript. No mathematical claim is marked as verified before CI succeeds.
- `Erdos1084/Recurrence.lean`: direct potential proof of the general removal-count bound. All three declarations passed CI at `f95dd16b00ea2aa832a43fd701da37af0f5cdea9` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51794686719)), with only standard axioms.
- `Erdos1084/Gram.lean`: squared-distance identity and positivity on the sum-zero hyperplane (equation (form) of the manuscript). Four declarations passed CI at `29d3ab5eeafcca5040e8cf01d580713cea01aa0b` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51795804216)), using only the three standard axioms.
- `Erdos1084/Center.lean`: weighted variance, critical center and contact-equivalence lemmas. Four declarations passed CI at `e77de03417e2f231a3063b196759beb671aa198f` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51796982963)), standard axioms only.
- `Erdos1084/Spectral.lean`: exclusion of two nonpositive blocks and eigenvector quadratic identity. Six declarations passed CI at `fa3c91de8de23dc0c1cd8de395dab6901fd17741` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51798624170)), standard axioms only.
- `Erdos1084/Affine.lean`: characterization and rank-nullity bound for the affine dependence space. Three declarations passed CI at `764499da3b094b194e1513adcc7ac2dbf85b5982` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51799498965)), standard axioms only.
- `Erdos1084/Perron.lean`: zero propagation, strict positivity, and uniqueness up to scalar of the connected nonnegative-matrix eigenvector. Three declarations passed CI at `d2b68bc2ef59fcf01097bcf97e52eeea10ab5135` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51800702176)), standard axioms only.
- `Erdos1084/PerronExistence.lean` exports a nonzero nonnegative eigenvector and the global bound `matrixQuadratic M z ≤ lam * (∑ i, (z i)^2)` for every `z` in `nonnegative_maximal_eigen_rayleigh`. The corollary `positive_maximal_eigen_rayleigh` gives a strictly positive eigenvector with the same bound for connected blocks. Both declarations and the revised proof of `nonnegative_maximal_eigen` are pending CI and axiom audit. The previous version passed the 29-declaration audit at `210101a`. [Baseline CI run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51802877738)
- `Erdos1084/Statements.lean`: defines the precise three desired proof obligations, without placeholder theorem proofs. The separation condition is explicit; before submission establish correspondence with the exact current Formal Conjectures definition.
- `Audit.lean`: prints axioms of each proved declaration.

## Attribution and scope

The matrix, spectral classification, center and successive-removal ideas are credited in the manuscript to [backlands420](https://github.com/backlands420/erdos-1084-near-cross-polytope). The new contributions are the lower-bound construction for 2d+3, stronger counting Lemma 6(v), and central-block nesting (Lemma 9). Formalizing the predecessor lemmas is necessary groundwork, not a new independent discovery. The exact d=15 construction (33 points, 466 contacts, 62 noncontacts) is a later regression checkpoint, not a general proof.

## Roadmap

1. Compile and independently audit the recurrence and integer inequalities, include negative controls.
2. Prove the general recurrence removal bound (Lemma 10) from the phasewise decreases; prove that the formal recursion agrees with the graph deletion process.
3. Formalize the squared-distance Gram identity and the rank/nullity argument, component decomposition and critical/super classification. Identify/derive the needed Perron–Frobenius lemmas in Mathlib, including support and positive vector.
4. Formalize the center lemma and the noncontact edge-count lemma, including its extra integer correction, then the bound on w, central block, nesting and deletion process. Assemble the structural theorem using the certified arithmetic.
5. Formalize cross-polytope contact classification, exceptional dimensions and constructive lower bounds (sign vectors and intermediate value theorem); close equality and structural statements without assumptions beyond the paper. Check correspondence with Formal Conjectures.
6. Require no unfinished proofs or new axioms; independent Comparator and Palomar preflight on an immutable snapshot. Obtain author confirmation of exact submission, and separate confirmation of permanent registration after editorial review. Only then add solved variants upstream.

The first progress is AI-assisted; authorship and source/license of the existing paper are preserved. Disclose exact provenance and review status for each new snapshot. We do not represent the previous review as validation of untested new Lean code.

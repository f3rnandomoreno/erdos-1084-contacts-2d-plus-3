# Erdős 1084 formalization — work in progress, not a certified solution

This branch prepares Theorem 1 of the existing manuscript (23 Dec 2026) for eventual independent Lean verification. It is not a Palomar submission yet. The general Erdős problem stays open. The original paper is externally reviewed by Erdős Problem a Day: https://erdosproblemaday.com/submission/y6g8x8. The original proof is not yet a full Lean proof.

## Initial milestone

The verified baseline is `lean-formalization` at `3d6e23468c2abdd2a9d641acac4a363c77829b98`. CI and the strict audit of 39 declarations passed at that commit, including the two-block proof of Lemma 2(a). [CI run 51805557368](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51805557368)

- `Erdos1084/Arithmetic.lean`: proposed kernel-checked replacement of the only finite certificate used in the paper, and the large-d edge-count arithmetic. These arithmetic results passed CI at commit `328cb91e64dd07761b2ec4575d89c780f6b672c8` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51794166591)), with only standard axioms, and depend on the geometric reduction proved separately in the manuscript. No mathematical claim is marked as verified before CI succeeds.
- `Erdos1084/Recurrence.lean`: direct potential proof of the general removal-count bound. All three declarations passed CI at `f95dd16b00ea2aa832a43fd701da37af0f5cdea9` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51794686719)), with only standard axioms.
- `Erdos1084/Gram.lean`: squared-distance identity and positivity on the sum-zero hyperplane (equation (form) of the manuscript). Four declarations passed CI at `29d3ab5eeafcca5040e8cf01d580713cea01aa0b` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51795804216)), using only the three standard axioms.
- `Erdos1084/Center.lean`: weighted variance, critical center and contact-equivalence lemmas. Four declarations passed CI at `e77de03417e2f231a3063b196759beb671aa198f` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51796982963)), standard axioms only.
- `Erdos1084/Spectral.lean`: exclusion of two nonpositive blocks and eigenvector quadratic identity. Six declarations passed CI at `fa3c91de8de23dc0c1cd8de395dab6901fd17741` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51798624170)), standard axioms only.
- `Erdos1084/Affine.lean` characterizes the affine dependence space and bounds its dimension by rank-nullity. Three declarations passed CI at `764499da3b094b194e1513adcc7ac2dbf85b5982` with standard axioms only. [CI run 51799498965](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51799498965)
- `Erdos1084/Perron.lean`: zero propagation, strict positivity, and uniqueness up to scalar of the connected nonnegative-matrix eigenvector. Three declarations passed CI at `d2b68bc2ef59fcf01097bcf97e52eeea10ab5135` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51800702176)), standard axioms only.
- `Erdos1084/PerronExistence.lean` exports a nonzero nonnegative eigenvector and the global bound `matrixQuadratic M z ≤ lam * (∑ i, (z i)^2)` for every `z` in `nonnegative_maximal_eigen_rayleigh`. The corollary `positive_maximal_eigen_rayleigh` gives a strictly positive eigenvector with the same bound for connected blocks. Both declarations and the revised proof of `nonnegative_maximal_eigen` passed CI at `f89996bca40b0fefc5ffff8404eb6612722153bb`, then the verified baseline for the strict 31-declaration audit. [CI run 51803642815](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51803642815)
- `Erdos1084/BlockClassification.lean` connects the global Rayleigh bound to Lemma 2(a). For two nonempty connected blocks indexed separately with unit cross distances, `subcritical_of_contact_blocks` obtains a positive maximal eigenvector of the second block with eigenvalue below one whenever the first has an eigenvalue above one. The proof extends the eigenvectors by zero to the disjoint union. `distanceBilinear_pos_of_subcritical` proves that the quadratic form of `I − N` is strictly positive on nonzero vectors when the global Rayleigh bound is below one.
- `Erdos1084/BlockAssembly.lean` gives the sigma-indexed component-kernel decomposition, the finrank identity, the affine relation dimension in the absence of a supercritical block, and the bound when one exists. CI and the strict audit of 63 declarations passed at `ee2d99d`.
- `Erdos1084/Statements.lean`: defines the precise three desired proof obligations, without placeholder theorem proofs. The separation condition is explicit; before submission establish correspondence with the exact current Formal Conjectures definition.
- `Audit.lean`: prints axioms of each proved declaration.

## Single-block nullity for Lemma 2(b) and (c)

- `Erdos1084/BlockNullity.lean` defines `distanceNullspace` as the linear kernel of `I − N`. The kernel is zero with `finrank` zero when the global Rayleigh bound is below one. For a connected separated block with a positive eigenvector at eigenvalue one, the kernel is the span of that vector and has `finrank` one. `noncontactMatrix_maximal_eigen_nullity` gives both implications for the maximal eigenvalue. The critical case and the Rayleigh existence proof share `noncontactMatrix_nonneg_of_separated` in `BlockClassification.lean`.
- `distanceKernel_mulVec_of_affineRelation` in `Erdos1084/Affine.lean` gives the constant vector in Lemma 2(c). Each coordinate equals `−∑ q, x q * ‖v q‖²`.

## Lemma 2(b) and the noncontact graph

- `Erdos1084/BlockConsequences.lean` gives the critical-block size bound, both counting conclusions of Lemma 2(b), and existence of a supercritical block at `n = 2d + 3` in the sigma formulation.
- `Erdos1084/NoncontactComponents.lean` verifies the block hypotheses on the connected components of the noncontact graph and gives supercritical existence at `n = 2d + 3`. CI and the 69-declaration audit passed at `c61a4e2` with standard axioms only. [CI run 51818447897](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51818447897)
- `Erdos1084/ComponentDimensions.lean` uses a linear equivalence of affine relation spaces along `G.verticesEquivSigmaConnectedComponent` to state the dimension formula and upper bound of parts (b) and (c) on the original vertex type. It also gives the critical component count bound under the manuscript's hypotheses and uniqueness of the supercritical component at `n = 2d + 3`. CI and the 75-declaration audit passed at `b38bca3` with standard axioms only. [CI run 51823422608](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51823422608)

## Counting lemma geometry

- `Erdos1084/CountingGeometry.lean` normalizes positive critical eigenvectors, realizes half the distance kernel as a Gram matrix on the critical sphere, and gives the inclusion in (i). For (ii), it excludes supercritical components in the sphere restriction. For (iii), it identifies each critical component's center with the sphere center and gives a noncontact from each point off the sphere to that component. The component count and containment in (ii), the cardinality bound in (iv), and the edge count in (v) remain pending. The five new declarations and the resulting 80-declaration audit are pending CI.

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

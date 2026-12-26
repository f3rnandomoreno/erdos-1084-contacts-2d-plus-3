# Lean formalization of Theorem 1 for Erdős Problem #1084

Lean 4.36.0 has checked all three parts of Theorem 1 from the 23 Dec 2026 manuscript. The theorem concerns `n = 2d + 3` and gives a partial result for Erdős Problem #1084. The original question about fixed `d ≥ 3` as `n → ∞` remains open. Erdős Problem a Day reviewed the manuscript. [Manuscript review](https://erdosproblemaday.com/submission/y6g8x8)

| Declaration | Manuscript claim |
| --- | --- |
| `theorem1_i : structuralGoal` | For `d ≥ 10`, a separated set of `2d + 3` points with at most `4d + 2` noncontacts contains a regular cross-polytope of edge length one. |
| `theorem1_ii : equalityGoal` | For `d ≥ 10`, the maximum contact count is `2d² + d + 3` when `d = 4m(m+1)` for a natural `m`, and `2d² + d + 1` otherwise. |
| `theorem1_iii : lowerGoal` | For `d ≥ 5`, the corresponding contact counts are lower bounds on the maximum. |

## Initial milestone

The first milestone was `lean-formalization` at `3d6e23468c2abdd2a9d641acac4a363c77829b98`. CI and the strict audit of 39 declarations passed at that commit, including the two-block proof of Lemma 2(a). [CI run 51805557368](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51805557368)

- `Erdos1084/Arithmetic.lean` gives a kernel-checked replacement for the finite certificate used in the paper and proves the large-d edge-count arithmetic. The arithmetic results passed CI at commit `328cb91e64dd07761b2ec4575d89c780f6b672c8` with standard axioms only. [CI run 51794166591](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51794166591)
- `Erdos1084/Recurrence.lean`: direct potential proof of the general removal-count bound. All three declarations passed CI at `f95dd16b00ea2aa832a43fd701da37af0f5cdea9` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51794686719)), with only standard axioms.
- `Erdos1084/Gram.lean`: squared-distance identity and positivity on the sum-zero hyperplane (equation (form) of the manuscript). Four declarations passed CI at `29d3ab5eeafcca5040e8cf01d580713cea01aa0b` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51795804216)), using only the three standard axioms.
- `Erdos1084/Center.lean`: weighted variance, critical center and contact-equivalence lemmas. Four declarations passed CI at `e77de03417e2f231a3063b196759beb671aa198f` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51796982963)), standard axioms only.
- `Erdos1084/Spectral.lean`: exclusion of two nonpositive blocks and eigenvector quadratic identity. Six declarations passed CI at `fa3c91de8de23dc0c1cd8de395dab6901fd17741` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51798624170)), standard axioms only.
- `Erdos1084/Affine.lean` characterizes the affine dependence space and bounds its dimension by rank-nullity. Three declarations passed CI at `764499da3b094b194e1513adcc7ac2dbf85b5982` with standard axioms only. [CI run 51799498965](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51799498965)
- `Erdos1084/Perron.lean`: zero propagation, strict positivity, and uniqueness up to scalar of the connected nonnegative-matrix eigenvector. Three declarations passed CI at `d2b68bc2ef59fcf01097bcf97e52eeea10ab5135` ([run](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51800702176)), standard axioms only.
- `Erdos1084/PerronExistence.lean` exports a nonzero nonnegative eigenvector and the global bound `matrixQuadratic M z ≤ lam * (∑ i, (z i)^2)` for every `z` in `nonnegative_maximal_eigen_rayleigh`. The corollary `positive_maximal_eigen_rayleigh` gives a strictly positive eigenvector with the same bound for connected blocks. Both declarations and the revised proof of `nonnegative_maximal_eigen` passed CI at `f89996bca40b0fefc5ffff8404eb6612722153bb`, then the verified baseline for the strict 31-declaration audit. [CI run 51803642815](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51803642815)
- `Erdos1084/BlockClassification.lean` connects the global Rayleigh bound to Lemma 2(a). For two nonempty connected blocks indexed separately with unit cross distances, `subcritical_of_contact_blocks` obtains a positive maximal eigenvector of the second block with eigenvalue below one whenever the first has an eigenvalue above one. The proof extends the eigenvectors by zero to the disjoint union. `distanceBilinear_pos_of_subcritical` proves that the quadratic form of `I − N` is strictly positive on nonzero vectors when the global Rayleigh bound is below one.
- `Erdos1084/BlockAssembly.lean` gives the sigma-indexed component-kernel decomposition, the finrank identity, the affine relation dimension in the absence of a supercritical block, and the bound when one exists. CI and the strict audit of 63 declarations passed at `ee2d99d`.
- `Erdos1084/Statements.lean` defines the three theorem statements with explicit separation. Correspondence with the current Formal Conjectures definition remains to be checked.
- `Audit.lean`: prints axioms of each proved declaration.

## Single-block nullity for Lemma 2(b) and (c)

- `Erdos1084/BlockNullity.lean` defines `distanceNullspace` as the linear kernel of `I − N`. The kernel is zero with `finrank` zero when the global Rayleigh bound is below one. For a connected separated block with a positive eigenvector at eigenvalue one, the kernel is the span of that vector and has `finrank` one. `noncontactMatrix_maximal_eigen_nullity` gives both implications for the maximal eigenvalue. The critical case and the Rayleigh existence proof share `noncontactMatrix_nonneg_of_separated` in `BlockClassification.lean`.
- `distanceKernel_mulVec_of_affineRelation` in `Erdos1084/Affine.lean` gives the constant vector in Lemma 2(c). Each coordinate equals `−∑ q, x q * ‖v q‖²`.

## Lemma 2(b) and the noncontact graph

- `Erdos1084/BlockConsequences.lean` gives the critical-block size bound, both counting conclusions of Lemma 2(b), and existence of a supercritical block at `n = 2d + 3` in the sigma formulation.
- `Erdos1084/NoncontactComponents.lean` verifies the block hypotheses on the connected components of the noncontact graph and gives supercritical existence at `n = 2d + 3`. CI and the 69-declaration audit passed at `c61a4e2` with standard axioms only. [CI run 51818447897](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51818447897)
- `Erdos1084/ComponentDimensions.lean` uses a linear equivalence of affine relation spaces along `G.verticesEquivSigmaConnectedComponent` to state the dimension formula and upper bound of parts (b) and (c) on the original vertex type. It also gives the critical component count bound under the manuscript's hypotheses and uniqueness of the supercritical component at `n = 2d + 3`. CI and the 75-declaration audit passed at `b38bca3` with standard axioms only. [CI run 51823422608](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51823422608)

## Counting lemma geometry

- `Erdos1084/CountingGeometry.lean` normalizes positive critical eigenvectors, realizes half the distance kernel as a Gram matrix on the critical sphere, and gives the inclusion in (i). For (ii), it excludes supercritical components in the sphere restriction. For (iii), it identifies each critical component's center with the sphere center and gives a noncontact from each point off the sphere to that component. CI and the 80-declaration audit passed at `b5ce024be04199070214ba92bcc3d62a54b1253c` with standard axioms only. [CI run 51825252988](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51825252988)
- `Erdos1084/CountingComponents.lean` adds eight declarations for the remaining assertions of (ii) and the bound in (iv). For a separated finite configuration in finite dimension, the combined theorem takes a supercritical component and an embedded connected critical subset of it with positive eigenvector weights summing to one. The sphere of the weighted center has `a ≥ 1` and `a ≥ n − d − i` critical components, all contained in the supercritical component. The packing proof gives `2a + w ≤ |Z|` and yields `n + w ≤ 2d + i`, the additive form of (iv). CI and the 88-declaration audit passed at `0f3ac4eb` with standard axioms only. [CI run 51830164861](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51830164861)

### Counting components report

| Declaration | Scope |
| --- | --- |
| `noncontact_eigenvalue_le_rayleigh_of_embedding` | Extends a nonzero eigenvector by zero and compares its eigenvalue to a global Rayleigh bound. |
| `noncontact_restricted_component_subset` | Maps any two vertices of a restricted component to the same ambient component. |
| `noncontact_restricted_component_maxEigenvalue_le` | Bounds the maximal eigenvalue of a restricted component by that of its ambient component. |
| `noncontact_component_subcritical_of_ne_supercritical` | Shows that every other ambient component is strictly subcritical. |
| `noncontact_restricted_critical_component_subset` | Places every restricted critical component inside the ambient supercritical component. |
| `noncontact_exists_critical_component_of_embedding` | Finds a critical component containing a connected critical subset when the ambient eigenvalues are at most one. |
| `noncontact_restricted_critical_component_packing` | Counts at least two vertices per critical component alongside all vertices outside the supercritical component that belong to the restriction. |
| `critical_sphere_component_counts` | Assembles (ii) and (iv) under the manuscript's critical-subset hypothesis. The positive count follows by embedding the subset into the sphere restriction and comparing Rayleigh bounds. |

## Counting edges

- `Erdos1084/CountingEdges.lean` proves the four-family graph counting inequality and the unit-equidistant cardinality bound. The verified CI baseline is `lean-formalization` at `5de566b8387a9807ed4e495b6c716504b0e1666d`, where the strict audit of 96 declarations passed with standard axioms only. [CI run 51833771438](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51833771438)
- `Erdos1084/CountingSphereEdges.lean` instantiates the four-family bound for Lemma 6(v). Supercriticality gives an off-sphere vertex, and counting (i) places it in the supercritical component. The proof uses ambient connectedness for the edges to the subcritical sphere components, counting (iii) for the edges to the critical components, and unit separation for the independent-set bound. The Lean changes for that stage are by GPT-6.2 Sol High. At `1a1e2e4`, CI audited 98 declarations with standard axioms only. [CI run 51836188210](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51836188210)

## Lemma `w` and the Rankin inequality

`Erdos1084/Rankin.lean` formalizes the finite sums and arithmetic at the end of Lemma `w` (`paper.tex`, lines 264–282).

| Declaration | Scope |
| --- | --- |
| `rankin_polynomial_bounds` | Bounds the sum of `(γ − ε)(γ + 1)` over all ordered pairs between `M²(1/D − ε)` and `2M(1 − ε)`. It uses the two moment bounds, diagonal entries equal to one, and off-diagonal entries in `[-1, ε]`. |
| `rankin_clear_denominators` | At `ε = 1/(w+1)`, uses positive `M` and `D` to obtain `M(w+1−D) ≤ 2Dw`. |
| `three_mul_w_le_two_mul_d_of_rankin_inequality` | Substitutes `M = 2D+w+1`, factors the inequality as in the paper, and uses integrality to obtain `3w ≤ 2d`. The dimension hypothesis is `D + w = d + 1` with `1 ≤ D`. |
| `three_mul_w_le_two_mul_d_of_gram_moments` | Combines the steps for a finite array with the stated cardinality, entry bounds, and moments. The same proof covers `w+1 ≤ D` and `w = 0`. |

The verified CI baseline is `lean-formalization` at `ac55a9bb30baf07506702fae645fd69724369c62`, where 102 declarations passed the audit with standard axioms only. [CI run 51838523055](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51838523055)

`Erdos1084/GramMoments.lean` supplies the moment bounds for the actual real Gram entries `γᵢⱼ = ⟪vᵢ, vⱼ⟫`, with sums over all ordered pairs, including the diagonal.

| Declaration | Scope |
| --- | --- |
| `gram_first_moment_nonneg` | Identifies the sum of the entries with the squared norm of the vector sum. The family is finite and the real inner-product space can have any dimension. |
| `gram_second_moment_lower_bound` | For `M` unit vectors in real dimension `D ≥ 1`, expands the sum of squared Gram entries in an orthonormal basis. The coordinate product sums have trace `M`, so Cauchy–Schwarz on their diagonal gives the lower bound `M²/D`. |
| `three_mul_w_le_two_mul_d_of_unit_vectors` | Applies Rankin to unit vectors with `D + w = d + 1`, `M = 2D + w + 1`, and `γᵢⱼ ≤ 1/(w+1)` for `i ≠ j`. The moments, diagonal entries, and lower entry bound follow from the real inner product. |

The verified CI baseline is `lean-formalization` at `41f568dc650dfeb83b6c4e4971d6f13e0509cd34`, where the audit of 105 declarations passed with standard axioms only. [CI run 51840871806](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51840871806)

`Erdos1084/WGeometry.lean` supplies the radius estimates and normalization when the sphere data are given.

| Declaration | Scope |
| --- | --- |
| `sum_pairwise_norm_sub_sq` | Expresses the ordered sum of squared distances as twice the family size times the sum of squared norms minus twice the squared norm of the vector sum. |
| `sq_radius_lower_bound_of_unit_separated` | Uses the identity and the lower bound of one on squared distances off the diagonal to prove `(w − 1)/(2w) ≤ r²` for `w ≥ 1` points on a common sphere. |
| `normalize_unit_separated_sphere` | For unit-separated vectors of common norm `ρ > 0` with `2wρ² ≤ w + 1`, scaling by `ρ⁻¹` gives unit vectors with off-diagonal inner products at most `1/(w+1)`. |
| `lemma_w_normalized_vectors` | Derives the bound on `ρ²` from the first family's radius and `ρ² = 1 − r²`, then applies the normalization result to the second family. |
| `three_mul_w_le_two_mul_d_of_sphere_families` | Applies `GramMoments` to `s − o` in a supplied subspace of dimension `D ≥ 1`. The hypotheses include `D + w = d + 1` and `|S| = 2D + w + 1`. |

The verified CI baseline is `lean-formalization` at `8285227bca125d5fd397cfb33442768f71f42740`, where the audit of 110 declarations passed with standard axioms only. [CI run 51843250299](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51843250299)

`Erdos1084/WCircumcenter.lean` constructs the sphere and subspace data for the geometric part of Lemma `w` (manuscript lines 264–282).

| Declaration | Scope |
| --- | --- |
| `unit_cross_distances_center` | For finite nonempty affinely independent `W` and a family `S` with two distinct points, unit cross-distances force every `s ∈ S` to project to the Mathlib circumcenter `o` of `W`. The vectors `s − o` lie in the orthogonal complement of the direction of `affineSpan W` and have common norm `ρ > 0`, with `ρ² = 1 − r²` for the circumradius `r`. The orthogonal complement has positive dimension. |
| `lemma_w_affineSpan_dimensions` | Gives dimension `w − 1` for the direction and `D + w = d + 1` for the orthogonal complement, where `d` is the ambient dimension. |
| `three_mul_w_le_two_mul_d_of_unit_cross_distances` | Applies `WGeometry` to these families in ambient dimension `d`, with internal unit separation in both families and total size `2d + 3`, to obtain `3w ≤ 2d`. |

Lean 4.36.0 checked this module locally against the existing Mathlib artifacts. The targeted audit of its three declarations found only `propext`, `Classical.choice`, and `Quot.sound`. `Audit.lean` lists 113 declarations for external CI.

The verified CI baseline is `lean-formalization` at `b4ad01ae2c031c0dc36181e5c4a0185055eaa498`, where the audit of 113 declarations passed with standard axioms only. [CI run 51845580966](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51845580966)

`Erdos1084/WComponents.lean` instantiates Lemma `w` for the noncontact graph.

| Declaration | Scope |
| --- | --- |
| `affineIndependent_outside_supercritical_component` | Every component of the restriction to `W` has maximal eigenvalue below one by comparison with its ambient component. The affine relation dimension formula then gives affine independence of `W`. |
| `three_mul_w_le_two_mul_d_of_supercritical_component` | For `n = 2d + 3`, proves `3w ≤ 2d` for the complement of the supercritical component. The empty complement is immediate. Otherwise the proof uses affine independence of `W`, two distinct points in `S`, and unit cross-distances to apply the circumcenter bound. |

Lean 4.36.0 checked `WComponents.lean` against the existing Mathlib artifacts. Both new declarations use only `propext`, `Classical.choice`, and `Quot.sound` in the targeted audit. `Audit.lean` lists 115 declarations for external CI.

## Removing points and central-block existence

`Erdos1084/GraphBlocks.lean` constructs maximal blocks in finite graphs. `Erdos1084/CentralBlock.lean` applies the incidence argument to these blocks for the existence part of the central-block lemma. The Lean proofs in this stage are by GPT-6.2 Sol High.

| Declaration | Scope |
| --- | --- |
| `IsCutVertex`, `IsBlock` | A cut vertex of a connected graph is a vertex whose deletion breaks reachability between remaining vertices. A block is a maximal connected subgraph whose vertex deletions are preconnected, including the empty deletion of a one-vertex block. |
| `exists_isBlock_ge`, `exists_block_containing_vertex`, `exists_block_containing_edge` | Finiteness lets any connected subgraph without cut vertices extend to a maximal one. In particular every vertex and every edge is covered by a block. |
| `IsBlock.reachable_after_delete` | After deleting a vertex of a block, the walks in the remaining subgraph give reachability in the corresponding ambient deletion. |
| `exists_mutual_neighbor_of_isAcyclic` | A choice of one neighbour at each vertex of a nonempty finite acyclic graph forces an edge whose endpoints choose each other. Without such an edge the choices would inject the vertices into the edge set, contradicting the forest edge bound. |
| `blockCutIncidence`, `exists_block_preferred_at_every_cut` | The incidence graph on the disjoint sum of block and cut-vertex labels has an edge exactly when the cut vertex belongs to the block. Under acyclicity and with at least one block, a choice of one incident block at each cut vertex gives a block chosen by all its incident cut vertices. This includes the case with zero cut vertices. |
| `exists_central_block_of_incidence` | The selected component at each cut vertex must meet an incident block away from that vertex. For incident blocks, intersection with the selected component must imply containment after deleting the vertex. Under these local hypotheses, a central block exists. |
| `exists_central_block_of_deleted_components` | For a connected ambient graph and supplied blocks with acyclic incidence, proves those two local hypotheses using coverage of edges incident to the cut vertices and reachability between the remaining vertices of each incident block in the deleted graph. The selected sets are connected components of the respective deleted graphs. |
| `graphBlockCutIncidence`, `exists_central_block_of_isAcyclic` | Uses the maximal blocks and cut vertices of the finite connected graph as labels. Block nonemptiness, edge coverage and reachability after deletion follow from the construction. Given acyclicity of this incidence graph, the theorem produces a central block for any selection of deletion components. |
| `NoncontactRobust`, `noncontact_robust_survivors` | For a separated configuration with a specified supercritical component, robustness asks for a supercritical survivor after deleting each vertex of that component. The survivor is unique, its vertices lie in the original supercritical component, and every other component after the deletion is strictly subcritical. |

Lean 4.36.0 checked both modules and the aggregate import locally using existing build artifacts. All 130 declarations in `Audit.lean`, including eight from this stage, passed the standard-axiom check.

### Acyclicity for maximal blocks

`Erdos1084/BlockUnions.lean` proves acyclicity for the actual maximal blocks of any simple graph.

| Declaration | Scope |
| --- | --- |
| `connected_no_cut_sup` | Two connected subgraphs without cut vertices have a connected union without cut vertices if they share two distinct vertices. At least one shared vertex survives each deletion. |
| `IsBlock.inter_verts_subsingleton` | Distinct maximal blocks share at most one vertex by maximality applied to their union. |
| `graphBlockCutIncidence_isAcyclic` | A hypothetical incidence cycle gives a connected union of its blocks. Removing the label of a deleted cut vertex from the cycle leaves a path through the remaining labels. This path connects the surviving parts of the blocks. Maximality then forces two distinct blocks on the cycle to coincide. |

Lean 4.36.0 checked the new module and the aggregate import using installed artifacts. The local CI audit check accepted all 133 declarations and found only standard axioms.

### Central-block existence for the noncontact graph

`Erdos1084/NoncontactCentralBlock.lean` proves the existence part of the central-block lemma in the manuscript for a robust, unit-separated configuration.

| Declaration | Scope |
| --- | --- |
| `componentDeletionEmbedding` | Embeds the induced deletion of a connected component into the ambient deletion by the same vertex. |
| `exists_component_of_componentDeletion` | An ambient deletion component contained in the original component is the image of a component of the restricted deletion, with equality of supports. |
| `noncontact_robust_survivors_in_component` | For every deleted vertex of the original supercritical component, identifies the support of the supercritical survivor in `H[Q]` after deletion with the image of a component of the deletion in `H[S_Q]`. |
| `exists_noncontact_central_block` | Applies block-cut incidence acyclicity to `H[S_Q]`. For each cut vertex of the resulting maximal block, all its remaining vertices belong to the supercritical survivor. The assumptions are unit separation, supercriticality of `S_Q`, and robustness. |

Lean 4.36.0 checked the new module and the aggregate import against installed artifacts. The CI audit validator accepted all 137 declarations locally with standard axioms only.

### Central-block lemma, part (a)

| Declaration | Scope |
| --- | --- |
| `IsBlock.cycle_support_subset` | If a cycle meets a maximal block at two distinct vertices, every vertex of the cycle belongs to the block. |
| `IsBlock.exists_separating_cut` | In a finite connected graph, any vertex outside a maximal block is separated from that block by deleting a cut vertex of the block. The component containing the exterior vertex is disjoint from the block, which has a surviving vertex. |
| `noncontact_central_block_exterior_subcritical` | For a unit-separated configuration, assumes that the surviving block vertices lie in a supercritical component of the ambient deletion at each cut vertex of the block. With that hypothesis, the separating component in the deletion restricted to `S_Q` has maximal eigenvalue strictly less than one. `exists_noncontact_central_block` supplies the centrality hypothesis in the robust case. |

Lean 4.36.0 checked `BlockUnions.lean`, `NoncontactCentralBlock.lean`, `CentralBlockSeparation.lean`, and the aggregate import locally using existing artifacts. The CI audit validator accepted all 140 declarations locally. Their axiom dependencies were limited to `propext`, `Classical.choice`, and `Quot.sound`.

### Central-block nesting (Lemma 9)

`Erdos1084/CentralBlockNesting.lean` proves Lemma 9 in full. For a robust unit-separated configuration with supercritical component `S_Q`, take a central block `B` and delete a vertex `s` of `B`. If the resulting configuration is robust, each vertex of any central block of its supercritical component projects to a vertex of `B` distinct from `s`.

| Declaration | Scope |
| --- | --- |
| `componentDeletionEmbedding_componentMk_eq_iff` | Vertices of the deletion restricted to `S_Q` belong to the same component exactly when their images do in the ambient deletion. |
| `noncontact_component_maxEigenvalue_le_of_embedding` | Compares maximal eigenvalues along a point-preserving embedding of component supports, including supports with different index types. |
| `noncontact_component_subcritical_of_meets_componentDeletion` | A connected restriction inside `S_Q` that avoids the deleted vertex and meets a subcritical component of the deletion is itself subcritical. |
| `NoncontactCentral` | Names the centrality condition used by the existing central-block existence and separation theorems. |
| `noncontact_central_block_nesting` | Uses the subcritical exterior component from Lemma 8(a). The proof handles both positions of its separating vertex relative to the survivor's central block. |

Lean 4.36.0 checked the new module, the aggregate import, and `Audit.lean` locally using existing artifacts. The CI audit validator accepted all 145 declarations with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`.

### Central-block nullity (Lemma 8(b))

`Erdos1084/CentralBlockNullity.lean` proves that every null vector on `S_Q` is determined by its coordinates on the central block. The row equations on an exterior component `J` have right-hand side `y u * N[J,u]`. The strict spectral bound in Lemma 8(a) gives a zero kernel for `I − N[J]`. In finite dimensions the resulting operator is surjective, so the exterior values are fixed multiples of `y u`.

| Declaration | Scope |
| --- | --- |
| `distanceNullspace_row_of_deleted_component`, `distanceNullspace_deleted_component_solution` | Derive the row equation and solve it uniformly for every null vector. |
| `noncontact_central_block_nullspace_restrict_injective` | Restriction to the coordinates of the central block is injective. |
| `noncontact_central_block_nullspace_zero_neighbor` | At a zero block coordinate, the exterior neighbors vanish. If all but one block neighbor vanish, its nonzero edge weight forces the last coordinate to vanish. |
| `noncontact_central_block_edge_nullity_le`, `noncontact_central_block_edge_affineRelation_finrank_le` | One endpoint determines the null vector. Lemma 2(c) gives the affine relation dimension bound of two. |
| `noncontact_central_block_cycle_nullity_le`, `noncontact_central_block_cycle_affineRelation_finrank_le` | An isomorphism with `cycleGraph (n + 3)` orders the block vertices. Propagation from two consecutive coordinates bounds the nullity by two and Lemma 2(c) bounds the affine relation dimension by three. |

### Initial bounds and one removal step (Lemma 11)

`Erdos1084/Recurrence.lean` adds `recurrence_excess_mono`. For integer excess `c ≥ 0` and size `b ≥ 2`, the update `c − 1 − (2c + b − 1) / b` is monotone in both arguments. The quotient is exactly `⌈2c/b⌉`.

`Erdos1084/BlockExcess.lean` defines `blockExcess B = |E(B)| − |V(B)|` and the natural-valued `cyclomaticNumber B`. On a connected finite subgraph, `blockExcess B = β(B) − 1` as integers. Both quantities are monotone under connected subgraph inclusion. An injective graph homomorphism between connected subgraphs also gives excess and size bounds. Deleting a vertex `s` with a surviving block vertex preserves connectedness, and the exact excess update is `blockExcess B − deg_B(s) + 1`. An attained maximum degree is at least the ceiling of the average degree. Thus a maximum-degree deletion under the current bounds `C, N` gives the next bounds `C − 1 − (2C + N − 1) / N` and `N − 1` for every connected subgraph of the remaining block.

`Erdos1084/RemovalStep.lean` gives the initial bounds `2d + w − 1` and `2d + 3 − w` from a component of size `2d + 3 − w` with at most `4d + 2` edges. For the step, given a robust configuration with a central block of nonnegative excess, it chooses a maximum-degree vertex in that block. If the restricted configuration has a robust supercritical component, every central block of that component obeys both next bounds. The proof uses Lemma 9 to embed the surviving central block into the connected deletion of the original block. The equality belongs to the integer recurrence defining the bounds and to the degree-based update for the whole deleted block. The surviving central block satisfies upper bounds.

CI verified 167 declarations at `3bd2432`, including the 12 public theorems and two definitions from this stage, with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`.

### Low-excess stopping case (Lemma 11)

| Declaration | Scope |
| --- | --- |
| `IsBlock.singleton_or_edge_or_cycle_of_cyclomaticNumber_le_one` | A finite block with cyclomatic number at most one is an isolated vertex of the ambient graph, a single edge, or a graph isomorphic to a cycle of length at least three. |
| `noncontact_central_block_affineRelation_finrank_le_of_excess_nonpos` | A central block of nonpositive excess in a supercritical component bounds the affine relation dimension of the entire configuration by three. Supercriticality rules out the isolated vertex case. |
| `noncontact_central_block_excess_pos_after_removals` | Starting with `2*d + 3` unit-separated points in dimension at most `d`, a deletion set `I` with `I.card + 2 ≤ d` leaves affine relation dimension at least four. Any central block in a surviving supercritical component therefore has positive excess. |

At `3ac999f`, the audit covered 170 declarations, including the three above, with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`.

### Removal process (Lemma 11)

`Erdos1084/RemovalProcess.lean` proves Lemma 11 as `noncontact_removal_process`. For `2d + 3` unit-separated points in ambient dimension `d` with at most `4d + 2` noncontact edges, take any original supercritical component `S` and let `w` count the vertices outside it. Under `T d w ≤ d − 2`, there is a deletion set contained in `S` with at most `T d w + 1` points. Every component on its complement has maximal eigenvalue at most one.

The proof derives `T d w + 2 ≤ d` from the stated bound and positivity of `T d w`. The induction carries the number of deletions already made and the remaining recurrence budget. A robust step deletes a maximum-degree vertex of a central block. Failure of robustness supplies the final single deletion. Flattening the nested deletions recovers a set on the original vertex type, and restriction preserves the absence of supercritical components.

Lean 4.36.0 checked the new module, the aggregate import, and the expanded Lemma 11 statement locally using existing artifacts. The CI workflow's audit validator accepted all 175 entries locally, including all five public declarations from `RemovalProcess.lean`, with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`.

### Theorem 1(i) through the critical pairs

`Erdos1084/Structural.lean` applies Lemma 11 and the original-configuration counting lemma for `d ≥ 10`, `2d + 3` unit-separated points, and at most `4d + 2` noncontacts. Here `w` counts the points outside the original supercritical component, `i` counts the points off the critical sphere, and `a` counts the sphere's critical components.

| Declaration | Scope |
| --- | --- |
| `T_le_sub_two_of_ten_le` | Combines the finite recurrence certificate for dimensions 10 through 21 with the general bound from dimension 22 to give `T d w ≤ d − 2` under `3w ≤ 2d`. |
| `noncontact_removal_critical_component` | Applies the bound on `w` and Lemma 11. The deletion set `I` lies in the original supercritical component. The remainder has at least `d + 4` points and no supercritical component. It has a critical component whose vertices all lie in the original supercritical component. |
| `noncontact_critical_sphere_counting_inputs` | Uses the weighted center of the surviving critical component for the counting lemma on the original configuration. Every survivor is on that sphere. This gives `i ≤ |I|`, `3 + w ≤ i`, `d + 3 − i ≤ a`, and the integer inequality `G(d,w,i) ≤ t(P)`, including the maximum term. |
| `noncontact_exists_sphere_with_critical_pairs` | The edge bounds force `w = 0` and `i = 3`. There is a sphere of squared radius `1/2` containing exactly `2d` of the original points, and its induced noncontact graph has exactly `d` components, each critical with two vertices. |

CI verified 179 declarations at `98b8031`, including the sphere and critical pairs.

### Theorem 1(i) in its finite-set formulation

`Erdos1084/CrossPolytope.lean` proves `theorem1_i : structuralGoal`. The positive eigenvector equations give distance `√2` in each two-point component. The sphere Gram identity makes the centered points antipodal and uses unit distances across components to give orthogonality. Scaling each chosen centered point by `√2` and indexing the axes by `Fin d` gives the orthonormal family in `ContainsCrossPolytope`.

| Declaration | Scope |
| --- | --- |
| `critical_pair_distance` | Forces the off-diagonal matrix entry to be one and the pair distance to be `√2`. |
| `orthonormal_of_critical_pairs_on_sphere` | Constructs an orthonormal axis for each critical pair and recovers both signed vertices at radius `1/√2`. |
| `noncontact_exists_cross_polytope` | Produces the center and signed orthonormal family for a finite indexing of points in a real inner-product space. |
| `noncontactGraph_edgeSet_ncard_finset` | Identifies the graph edge count on the point subtype with the unordered-pair count `noncontactNum`. |
| `theorem1_i` | Proves the existing `structuralGoal` with its exact hypotheses and conclusion. |

Codex authored the five Lean declarations in this stage. Lean 4.36.0 checked the new module, the aggregate import, and an expanded finite-set application locally using existing dependency artifacts. The CI workflow's audit validator accepted all 184 declarations locally with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`.

### Contacts with the cross-polytope (Section 3)

`Erdos1084/CrossPolytopeContacts.lean` formalizes the outside-point lemma in a translated orthonormal basis. The separation hypothesis already excludes membership in the vertex set, since a vertex has distance zero from itself. The proof expresses separation as a bound on each centered coordinate and derives the contact equation for each signed axis.

| Declaration | Scope |
| --- | --- |
| `signValue`, `crossPolytopeVertex`, `crossPolytopeVertices` | Encode the two signs and the translated signed vertices at radius `1/√2`. |
| `crossPolytopeContactCount` | Counts the vertices at unit distance from a point. |
| `contactRadius`, `contactThreshold`, `signPoint` | Define the manuscript's `c`, `h*`, and `z(s)` in basis coordinates. |
| `crossPolytopeVertex_injective`, `crossPolytopeVertices_card` | The signed labels give distinct vertices, so the vertex set has size `2d`. |
| `containsCrossPolytope_iff_exists_vertices_subset` | Identifies `ContainsCrossPolytope` from part (i) with inclusion of the signed vertex set for some center and basis. |
| `contactRadius_eq_iff` | In positive dimension, `c` is the unique nonnegative solution of `d*a² − 1/2 = √2*a`. |
| `signPoint_coord`, `dist_crossPolytopeVertex_sq` | Give the centered coordinates of `z(s)` and the squared distance from any point to a signed vertex. |
| `signPoint_separated`, `crossPolytope_contact_classification` | Every sign point is separated from the vertex set. A separated point has at most `d` contacts, with equality exactly at sign points, in positive dimension. |
| `contactThreshold_mul`, `signPoint_dist_sq` | Establish `4c²h* = 1` for positive `d` and express squared distance as `4c²` times Hamming distance. |
| `signPoint_dist_ge_one_iff`, `signPoint_dist_eq_one_iff` | Identify separation with Hamming distance at least `h*` and contact with Hamming distance equal to `h*`. |
| `contactThreshold_eq_natCast_iff`, `contactThreshold_integral_iff_exceptional` | The threshold is integral exactly for `d = 4m(m+1)` and then equals `2m²`. The arithmetic statement also includes `d = 0`, as in `Exceptional`. |
| `exceptional_of_full_crossPolytope_contacts` | A unit-distance pair of separated points with `d` contacts each forces an exceptional dimension. |

The existing draft is from GPT-6.2 Sol High, with proof fixes and integration by Codex. The CI baseline at `6ab054f` covers 184 declarations. Lean 4.36.0 checked the new module, the aggregate import, and examples linking part (i) to the contact classification and checking dimensions 24 and 15. The workflow's validator accepted all 206 audit entries locally, including all 22 new public declarations, with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`.

### Upper bound in Theorem 1(ii)

`Erdos1084/UpperBound.lean` proves `f d (2 * d + 3) ≤ expectedContacts d` for `d ≥ 10`, using the definitions in `Statements.lean`.

| Declaration | Scope |
| --- | --- |
| `contactNum_add_noncontactNum` | Partitions the distinct unordered pairs of a separated set into contacts and noncontacts. |
| `contactNum_union` | Splits the contact count for a disjoint union into the two internal counts and the sum of mixed contacts. |
| `crossPolytope_contactNum` | Counts the `d` antipodal noncontacts and obtains exactly `2 * d * (d - 1)` contacts among the signed vertices. |
| `contactNum_le_expectedContacts_of_vertices_subset` | Gives the tally for any separated set of size `2 * d + 3` containing the signed vertices in positive dimension. Each extra point makes at most `d` vertex contacts. In a nonexceptional dimension, if `k` of the three extra points each make `d` contacts, at least `3 - k` vertex contacts and `k.choose 2` extra-point contacts are missing from the exceptional bound. |
| `contactNum_le_expectedContacts` | Uses the unordered-pair partition to invoke `theorem1_i` when the contact count exceeds the target. |
| `theorem1_ii_upper` | Passes the finite-set bound through the supremum defining `f`. |

Sol High authored this stage. Lean 4.36.0 checked the upper-bound module, the aggregate import, and all 212 audit entries locally using the existing artifacts from the 206-declaration CI baseline at `d437308`. The axiom audit allows `propext`, `Classical.choice`, and `Quot.sound`.

### Exceptional lower bound in Theorem 1(iii)

`theorem1_iii_exceptional` proves `expectedContacts d ≤ f d (2 * d + 3)` under `5 ≤ d` and `Exceptional d`. In [`Erdos1084/LowerBound.lean`](Erdos1084/LowerBound.lean), `exists_exceptional_configuration` takes three sign points with disjoint blocks of `m²` negative coordinates. Each point makes `d` contacts with the separated cross-polytope, and every pair of sign points has Hamming distance `2m²` and Euclidean distance one. The union is separated, has `2 * d + 3` points, and has exactly `2 * d * d + d + 3` contacts.

The coordinate-block and Hamming-distance lemmas apply to arbitrary block sizes. `crossPolytope_union_tally` proves disjointness from the distance hypotheses and gives the size, separation, and exact contact count of the union. `contactNum_le_f` passes any separated configuration's count through the supremum defining `f`.

Codex authored the Lean changes on top of the 212-declaration CI baseline at `18b4de9`. Lean 4.36.0 checked the touched modules and aggregate import using existing artifacts. The CI validator accepted all 220 audit entries locally with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`. Local examples checked the 19-point witness with 139 contacts in dimension 8 and equality in dimension 24.

### Nonexceptional lower bound and completion of Theorem 1

[`Erdos1084/NonexceptionalLowerBound.lean`](Erdos1084/NonexceptionalLowerBound.lean) formalizes the construction for `d ≥ 5` with `¬ Exceptional d`. The floor bounds for `h = ⌊h*⌋` allow two disjoint blocks of `h` negative signs outside the first coordinate. The two sign points are strictly separated because their Hamming distance is `2h > h*`. The proof constructs the continuous larger root `a(u)` of `√2 a = u² + (d − 1)a² − 1/2` on `[-c, c]`, where `c = contactRadius d`. The intermediate value theorem gives an interior `u` for which `(u, a(u), …, a(u))` touches both sign points. This point is separated from every cross-polytope vertex and touches exactly `d − 1` of them. The union has `2d + 3` points and exactly `2d² + d + 1` contacts.

`theorem1_iii_nonexceptional` turns this witness into a lower bound. `theorem1_iii` joins the two lower-bound cases, and `theorem1_ii` combines the lower bound with `theorem1_ii_upper`. The aggregate `Erdos1084` import exposes all three parts.

Sol High drafted this module on top of `d0fcc6f`, the 220-declaration baseline. Codex corrected the proof and integrated the module. Lean 4.36.0 checked the module, the aggregate import, and the fully expanded signatures for all three parts locally using existing artifacts. The CI workflow's validator accepted all 233 audit entries locally, including the 13 new public declarations, with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Attribution and scope

The matrix, spectral classification, center and successive-removal ideas are credited in the manuscript to [backlands420](https://github.com/backlands420/erdos-1084-near-cross-polytope). The new contributions are the lower-bound construction for 2d+3, stronger counting Lemma 6(v), and central-block nesting (Lemma 9). Formalizing the predecessor lemmas is necessary groundwork, not a new independent discovery. The exact d=15 construction (33 points, 466 contacts, 62 noncontacts) is a later regression checkpoint, not a general proof.

## Review status

GitHub Actions verified the completed Lean snapshot and audited 233 declarations at `a6304c629f2fa88a7f094f50463fd487a35628aa`, using only `propext`, `Classical.choice`, and `Quot.sound`. The Erdős Problem a Day AI review covers the original manuscript. The local Palomar draft includes a Lean-checked comparison with the pinned Formal Conjectures definitions. The official Palomar mechanical run and human peer review remain pending. [CI run 51907899376](https://github.com/f3rnandomoreno/erdos-1084-contacts-2d-plus-3/actions/runs/51907899376) · [Local Palomar candidate](README-PALOMAR.md)

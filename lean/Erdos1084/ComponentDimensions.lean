module

public import Erdos1084.NoncontactComponents

@[expose] public section

/-! Affine relation dimensions for the noncontact components in the original vertex indexing. -/
namespace Erdos1084

open scoped Finset
open Module (finrank)

variable {α β E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reindexing the points and their coefficients by the same equivalence preserves affine relations. -/
noncomputable def affineRelation_reindex_equiv [Fintype β] (v : α → E) (e : α ≃ β) :
    LinearMap.ker (affineRelationMap v) ≃ₗ[ℝ]
      LinearMap.ker (affineRelationMap (v ∘ e.symm)) := by
  have hmap (x : α → ℝ) :
      affineRelationMap (v ∘ e.symm) (x ∘ e.symm) = affineRelationMap v x := by
    rw [affineRelationMap_apply, affineRelationMap_apply]
    exact congrArg₂ Prod.mk (e.symm.sum_comp x) (e.symm.sum_comp fun p => x p • v p)
  exact
    { toFun := fun x => ⟨(x : α → ℝ) ∘ e.symm, LinearMap.mem_ker.mpr (by
        rw [hmap]
        exact LinearMap.mem_ker.mp x.property)⟩
      invFun := fun x => ⟨(x : β → ℝ) ∘ e, LinearMap.mem_ker.mpr (by
        have hcoeff : ((x : β → ℝ) ∘ e) ∘ e.symm = (x : β → ℝ) := by
          funext p
          exact congrArg (x : β → ℝ) (e.apply_symm_apply p)
        rw [← hmap ((x : β → ℝ) ∘ e), hcoeff]
        exact LinearMap.mem_ker.mp x.property)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext p
        change (x : α → ℝ) (e.symm (e p)) = (x : α → ℝ) p
        rw [Equiv.symm_apply_apply]
      right_inv := by
        intro x
        apply Subtype.ext
        funext p
        change (x : β → ℝ) (e (e.symm p)) = (x : β → ℝ) p
        rw [Equiv.apply_symm_apply]
      map_add' := by
        intro x y
        apply Subtype.ext
        rfl
      map_smul' := by
        intro r x
        apply Subtype.ext
        rfl }

/-- The maximal eigenvalue of a noncontact component, with its positive eigenvector
and global Rayleigh bound as a certificate. -/
noncomputable def noncontactComponentMaxEigenvalue (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (c : (noncontactGraph v).ConnectedComponent) :
    letI : Fintype c := Fintype.ofFinite c
    { lam : ℝ // ∃ y : c → ℝ, (∀ p, 0 < y p) ∧
      RowEigen (noncontactMatrix (fun p : c => v p)) y lam ∧
      ∀ x : c → ℝ, matrixQuadratic (noncontactMatrix (fun p : c => v p)) x ≤
        lam * (∑ p, x p ^ 2) } := by
  letI : Fintype c := Fintype.ofFinite c
  letI : Nonempty c := c.connected_toSimpleGraph.nonempty
  have hblocks := noncontactGraph_component_blocks v hsep
  exact Classical.indefiniteDescription _
    (noncontactMatrix_maximal_eigen_rayleigh (fun p : c => v p) (hblocks.2.1 c) (hblocks.2.2 c))

open Classical in
/-- Lemma 2(b) in the original indexing. In the absence of a supercritical component,
the affine relation dimension is the critical component count minus one, truncated at zero. -/
theorem affineRelation_finrank_of_no_supercritical_component (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hle : ∀ c, (noncontactComponentMaxEigenvalue v hsep c).val ≤ 1) :
    letI : Fintype (noncontactGraph v).ConnectedComponent := Fintype.ofFinite _
    finrank ℝ (LinearMap.ker (affineRelationMap v)) =
      (Finset.univ.filter fun c => (noncontactComponentMaxEigenvalue v hsep c).val = 1).card - 1 := by
  classical
  let G := noncontactGraph v
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite c
  letI (c : G.ConnectedComponent) : Nonempty c := c.connected_toSimpleGraph.nonempty
  let points (c : G.ConnectedComponent) (p : c) := v p
  let lam (c : G.ConnectedComponent) := (noncontactComponentMaxEigenvalue v hsep c).val
  obtain ⟨hcross, hblockSep, hcon⟩ := noncontactGraph_component_blocks v hsep
  choose y hy he hbound using fun c : G.ConnectedComponent =>
    (noncontactComponentMaxEigenvalue v hsep c).property
  have hpoints : v ∘ G.verticesEquivSigmaConnectedComponent.symm = Sigma.uncurry points := by
    funext p
    cases p
    rfl
  calc
    _ = finrank ℝ (LinearMap.ker (affineRelationMap (v ∘ G.verticesEquivSigmaConnectedComponent.symm))) :=
      (affineRelation_reindex_equiv v G.verticesEquivSigmaConnectedComponent).finrank_eq
    _ = finrank ℝ (LinearMap.ker (affineRelationMap (Sigma.uncurry points))) :=
      congrArg (fun w : (Σ c : G.ConnectedComponent, c) → E =>
        finrank ℝ (LinearMap.ker (affineRelationMap w))) hpoints
    _ = _ := affineRelation_sigma_finrank_of_no_super
      points hcross hblockSep hcon lam y hy he hbound hle

/-- Lemma 2(c) in the original indexing, for a supercritical noncontact component. -/
theorem affineRelation_finrank_le_of_supercritical_component (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (c : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep c).val) :
    letI : Fintype c := Fintype.ofFinite c
    finrank ℝ (LinearMap.ker (affineRelationMap v)) ≤
      finrank ℝ (distanceNullspace (fun p : c => v p)) + 1 := by
  classical
  let G := noncontactGraph v
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI (i : G.ConnectedComponent) : Fintype i := Fintype.ofFinite i
  letI (i : G.ConnectedComponent) : Nonempty i := i.connected_toSimpleGraph.nonempty
  let points (i : G.ConnectedComponent) (p : i) := v p
  obtain ⟨hcross, hblockSep, hcon⟩ := noncontactGraph_component_blocks v hsep
  obtain ⟨y, hy, he, _⟩ := (noncontactComponentMaxEigenvalue v hsep c).property
  have hyne : ∃ p, y p ≠ 0 := by
    obtain ⟨p⟩ := c.connected_toSimpleGraph.nonempty
    exact ⟨p, (hy p).ne'⟩
  have hpoints : v ∘ G.verticesEquivSigmaConnectedComponent.symm = Sigma.uncurry points := by
    funext p
    cases p
    rfl
  calc
    _ = finrank ℝ (LinearMap.ker (affineRelationMap (v ∘ G.verticesEquivSigmaConnectedComponent.symm))) :=
      (affineRelation_reindex_equiv v G.verticesEquivSigmaConnectedComponent).finrank_eq
    _ = finrank ℝ (LinearMap.ker (affineRelationMap (Sigma.uncurry points))) :=
      congrArg (fun w : (Σ i : G.ConnectedComponent, i) → E =>
        finrank ℝ (LinearMap.ker (affineRelationMap w))) hpoints
    _ ≤ _ := affineRelation_sigma_finrank_le_of_super
      points hcross hblockSep hcon c _ y hsuper hyne he

open Classical in
/-- Under either hypothesis of Lemma 2(b), the critical component count is positive
and at least n − d. -/
theorem critical_component_count_of_no_super [FiniteDimensional ℝ E] (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hle : ∀ c, (noncontactComponentMaxEigenvalue v hsep c).val ≤ 1) :
    letI : Fintype (noncontactGraph v).ConnectedComponent := Fintype.ofFinite _
    let a := (Finset.univ.filter fun c => (noncontactComponentMaxEigenvalue v hsep c).val = 1).card
    (0 < a ∨ finrank ℝ E + 2 ≤ Fintype.card α) →
      Fintype.card α - finrank ℝ E ≤ a ∧ 0 < a := by
  classical
  dsimp only
  intro h
  have hdim := affineRelation_dimension v
  rw [affineRelation_finrank_of_no_supercritical_component v hsep hle] at hdim
  rcases h with ha | hn <;> omega

/-- At n = 2d + 3 there is exactly one supercritical noncontact component. -/
theorem existsUnique_supercritical_component_of_card_eq_two_mul_add_three
    [FiniteDimensional ℝ E] (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hcard : Fintype.card α = 2 * finrank ℝ E + 3) :
    ∃! c, 1 < (noncontactComponentMaxEigenvalue v hsep c).val := by
  classical
  let G := noncontactGraph v
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite c
  letI (c : G.ConnectedComponent) : Nonempty c := c.connected_toSimpleGraph.nonempty
  let points (c : G.ConnectedComponent) (p : c) := v p
  let lam (c : G.ConnectedComponent) := (noncontactComponentMaxEigenvalue v hsep c).val
  obtain ⟨hcross, hblockSep, hcon⟩ := noncontactGraph_component_blocks v hsep
  choose y hy he hbound using fun c : G.ConnectedComponent =>
    (noncontactComponentMaxEigenvalue v hsep c).property
  have hsize : Fintype.card (Σ c : G.ConnectedComponent, c) = 2 * finrank ℝ E + 3 :=
    (Fintype.card_congr G.verticesEquivSigmaConnectedComponent.symm).trans hcard
  obtain ⟨i, hi⟩ := exists_supercritical_block_of_card_eq_two_mul_add_three
    points hcross hblockSep hcon lam y hy he hbound hsize
  have hne (c : G.ConnectedComponent) : ∃ p, y c p ≠ 0 := by
    obtain ⟨p⟩ := c.connected_toSimpleGraph.nonempty
    exact ⟨p, (hy c p).ne'⟩
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  obtain ⟨tau, _, htau, _, _, hboundj⟩ :=
    subcritical_of_contact_blocks (points i) (points j) (hblockSep i) (hblockSep j)
      (hcon i) (hcon j) (hcross i j (Ne.symm hji)) (lam i) (y i) hi (hne i) (he i)
  have hpos := sum_sq_pos_of_exists_ne_zero (y j) (hne j)
  have heq := distanceBilinear_eigen (points j) (y j) (1 - lam j)
    (distanceKernel_eigen_of_noncontact (points j) (y j) (lam j) (he j))
  rw [distanceBilinear_eq_sum_sq_sub_noncontact, sub_mul, one_mul] at heq
  have hquad : matrixQuadratic (noncontactMatrix (points j)) (y j) =
      lam j * (∑ p, y j p ^ 2) := by
    linarith only [heq]
  have hle := hboundj (y j)
  rw [hquad] at hle
  have hj' : 1 < lam j := hj
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right (htau.trans hj') hpos)

end Erdos1084

module

public import Erdos1084.Affine
public import Erdos1084.BlockNullity

@[expose] public section

/-! Assembly of the component kernels and affine dimensions in Lemma 2(b) and (c). -/
namespace Erdos1084

open scoped Finset
open Module (finrank)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ : Type*} {ι : κ → Type*}

/-- Every pair in distinct blocks is at distance one. -/
def UnitCrossDistances (v : (i : κ) → ι i → E) : Prop :=
  ∀ i j, i ≠ j → ∀ (p : ι i) (q : ι j), ‖v i p - v j q‖ = 1

section Blocks

variable [Fintype κ] [∀ i, Fintype (ι i)]

lemma distanceKernel_sigma_row (v : (i : κ) → ι i → E) (hcross : UnitCrossDistances v)
    (x : Sigma ι → ℝ) (i : κ) (p : ι i) :
    (∑ q, distanceKernel (Sigma.uncurry v) ⟨i, p⟩ q * x q) =
      ∑ q, distanceKernel (v i) p q * x ⟨i, q⟩ := by
  classical
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro q _
    change (1 - ‖v i p - v j q‖ ^ 2) * x ⟨j, q⟩ = 0
    simp [hcross i j (Ne.symm hji) p q]
  · simp

lemma mem_distanceNullspace_sigma_iff (v : (i : κ) → ι i → E)
    (hcross : UnitCrossDistances v) (x : Sigma ι → ℝ) :
    x ∈ distanceNullspace (Sigma.uncurry v) ↔
      ∀ i, (fun p : ι i => x ⟨i, p⟩) ∈ distanceNullspace (v i) := by
  constructor
  · intro hx i
    apply (mem_distanceNullspace_iff (v i) _).mpr
    intro p
    rw [← distanceKernel_sigma_row v hcross x i p]
    exact (mem_distanceNullspace_iff (Sigma.uncurry v) x).mp hx ⟨i, p⟩
  · intro hx
    apply (mem_distanceNullspace_iff (Sigma.uncurry v) x).mpr
    rintro ⟨i, p⟩
    rw [distanceKernel_sigma_row v hcross x i p]
    exact (mem_distanceNullspace_iff (v i) _).mp (hx i) p

/-- Restriction to blocks and assembly of a family of block vectors are inverse linear maps. -/
noncomputable def distanceNullspace_sigma_equiv (v : (i : κ) → ι i → E)
    (hcross : UnitCrossDistances v) :
    distanceNullspace (Sigma.uncurry v) ≃ₗ[ℝ] (∀ i, distanceNullspace (v i)) where
  toFun x i := ⟨fun p => (x : Sigma ι → ℝ) ⟨i, p⟩,
    (mem_distanceNullspace_sigma_iff v hcross _).mp x.property i⟩
  invFun x := ⟨fun p => (x p.1 : ι p.1 → ℝ) p.2,
    (mem_distanceNullspace_sigma_iff v hcross _).mpr fun i => (x i).property⟩
  left_inv x := by
    apply Subtype.ext
    funext p
    cases p
    rfl
  right_inv x := by
    funext i
    apply Subtype.ext
    rfl
  map_add' x y := by
    funext i
    apply Subtype.ext
    rfl
  map_smul' c x := by
    funext i
    apply Subtype.ext
    rfl

theorem distanceNullspace_sigma_finrank (v : (i : κ) → ι i → E)
    (hcross : UnitCrossDistances v) :
    finrank ℝ (distanceNullspace (Sigma.uncurry v)) =
      ∑ i, finrank ℝ (distanceNullspace (v i)) :=
  (distanceNullspace_sigma_equiv v hcross).finrank_eq.trans (Module.finrank_pi_fintype ℝ)

lemma distanceBilinear_sigma_self (v : (i : κ) → ι i → E)
    (hcross : UnitCrossDistances v) (x : Sigma ι → ℝ) :
    distanceBilinear (Sigma.uncurry v) x x =
      ∑ i, distanceBilinear (v i) (fun p => x ⟨i, p⟩) (fun p => x ⟨i, p⟩) := by
  rw [distanceBilinear_self, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [distanceBilinear_self]
  simp only [distanceKernel_sigma_row v hcross]

end Blocks

section AffineDimension

variable {α : Type*} [Fintype α]

/-- The sum of the coefficients, restricted to the kernel of I − N. -/
noncomputable def distanceNullspaceSum (v : α → E) : distanceNullspace v →ₗ[ℝ] ℝ where
  toFun x := ∑ p, (x : α → ℝ) p
  map_add' x y := by
    change (∑ p, ((x : α → ℝ) p + (y : α → ℝ) p)) = _
    rw [Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ p, c * (x : α → ℝ) p) = c * (∑ p, (x : α → ℝ) p)
    rw [Finset.mul_sum]

lemma mem_affineRelation_iff_sumZero_of_nonneg (v : α → E)
    (hpos : ∀ x, 0 ≤ distanceBilinear v x x) (x : α → ℝ) :
    x ∈ LinearMap.ker (affineRelationMap v) ↔
      (∑ p, x p = 0) ∧ x ∈ distanceNullspace v := by
  have hform (z : α → ℝ) :
      dotProduct (star z) ((distanceKernel v).mulVec z) = distanceBilinear v z z := by
    rw [distanceBilinear_self]
    simp only [star_trivial, dotProduct, Matrix.mulVec]
  have hpsd : (distanceKernel v).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · change (distanceKernel v).conjTranspose = distanceKernel v
      ext p q
      change star (1 - ‖v q - v p‖ ^ 2) = 1 - ‖v p - v q‖ ^ 2
      rw [star_trivial, norm_sub_rev (v q) (v p)]
    · intro z
      rw [hform]
      exact hpos z
  rw [mem_affineRelation_iff]
  apply and_congr_right
  intro _
  rw [← hform, hpsd.dotProduct_mulVec_zero_iff, mem_distanceNullspace_iff]
  exact ⟨fun h p => congrFun h p, fun h => funext h⟩

/-- For a positive semidefinite I − N, the affine relations are its sum-zero kernel. -/
noncomputable def affineRelation_equiv_sumZero_of_nonneg (v : α → E)
    (hpos : ∀ x, 0 ≤ distanceBilinear v x x) :
    LinearMap.ker (affineRelationMap v) ≃ₗ[ℝ] LinearMap.ker (distanceNullspaceSum v) where
  toFun x := by
    obtain ⟨hs, hk⟩ := (mem_affineRelation_iff_sumZero_of_nonneg v hpos _).mp x.property
    exact ⟨⟨x.1, hk⟩, LinearMap.mem_ker.mpr hs⟩
  invFun x := ⟨x.1.1, (mem_affineRelation_iff_sumZero_of_nonneg v hpos _).mpr
    ⟨LinearMap.mem_ker.mp x.property, x.1.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  map_smul' c x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl

/-- A nonzero sum functional drops the kernel dimension by one. The formula also
covers a zero-dimensional domain. -/
theorem distanceNullspaceSum_finrank_ker (v : α → E)
    (h : 0 < finrank ℝ (distanceNullspace v) → ∃ z, distanceNullspaceSum v z ≠ 0) :
    finrank ℝ (LinearMap.ker (distanceNullspaceSum v)) = finrank ℝ (distanceNullspace v) - 1 := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (distanceNullspaceSum v)
  by_cases hpos : 0 < finrank ℝ (distanceNullspace v)
  · obtain ⟨z, hz⟩ := h hpos
    have hsurj : Function.Surjective (distanceNullspaceSum v) := by
      intro t
      refine ⟨(t / distanceNullspaceSum v z) • z, ?_⟩
      rw [map_smul]
      change (t / distanceNullspaceSum v z) * distanceNullspaceSum v z = t
      exact div_mul_cancel₀ _ hz
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank
    omega
  · omega

/-- On affine relations, the scalar in the constant-row equation is a linear functional.
Its kernel injects into the kernel of I − N. -/
theorem affineRelation_finrank_le_distanceNullspace_add_one (v : α → E) :
    finrank ℝ (LinearMap.ker (affineRelationMap v)) ≤ finrank ℝ (distanceNullspace v) + 1 := by
  let relation := LinearMap.ker (affineRelationMap v)
  let scalar : relation →ₗ[ℝ] ℝ :=
    (Fintype.linearCombination ℝ (fun q : α => ‖v q‖ ^ 2)).comp relation.subtype
  have hker (x : LinearMap.ker scalar) : x.1.1 ∈ distanceNullspace v := by
    have hx : Fintype.linearCombination ℝ (fun q : α => ‖v q‖ ^ 2) x.1.1 = 0 :=
      LinearMap.mem_ker.mp x.property
    rw [Fintype.linearCombination_apply] at hx
    simp only [smul_eq_mul] at hx
    have hrow := distanceKernel_mulVec_of_affineRelation v x.1.1 x.1.2
    rw [hx, neg_zero] at hrow
    apply (mem_distanceNullspace_iff v _).mpr
    intro p
    exact congrFun hrow p
  let incl : LinearMap.ker scalar →ₗ[ℝ] distanceNullspace v :=
    LinearMap.codRestrict _ (relation.subtype.comp (LinearMap.ker scalar).subtype) hker
  have hinj : Function.Injective incl := by
    intro x y heq
    apply Subtype.ext
    apply Subtype.ext
    change x.1.1 = y.1.1
    exact congrArg (fun z : distanceNullspace v => (z : α → ℝ)) heq
  have hk := Submodule.finrank_le (LinearMap.range incl)
  rw [LinearMap.finrank_range_of_inj hinj] at hk
  have hr := Submodule.finrank_le (LinearMap.range scalar)
  rw [Module.finrank_self] at hr
  have hdim := LinearMap.finrank_range_add_finrank_ker scalar
  change finrank ℝ (LinearMap.range scalar) + finrank ℝ (LinearMap.ker scalar) =
    finrank ℝ (LinearMap.ker (affineRelationMap v)) at hdim
  omega

end AffineDimension

section Classification

variable [Fintype κ] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]

lemma distanceNullspaceSum_sigma_extend (v : (i : κ) → ι i → E)
    (hcross : UnitCrossDistances v) [DecidableEq κ] (i : κ) (z : distanceNullspace (v i)) :
    distanceNullspaceSum (Sigma.uncurry v)
      ((distanceNullspace_sigma_equiv v hcross).symm (Pi.single i z)) =
        distanceNullspaceSum (v i) z := by
  change (∑ p : Sigma ι,
    ((Pi.single i z : ∀ j, distanceNullspace (v j)) p.1 : ι p.1 → ℝ) p.2) =
      ∑ p, (z : ι i → ℝ) p
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · change (∑ y : ι i,
      ((Pi.single i z : ∀ k, distanceNullspace (v k)) i : ι i → ℝ) y) =
        ∑ y : ι i, (z : ι i → ℝ) y
    rw [Pi.single_eq_same]
  · intro j _ hji
    change (∑ y : ι j,
      ((Pi.single i z : ∀ k, distanceNullspace (v k)) j : ι j → ℝ) y) = 0
    rw [Pi.single_eq_of_ne hji]
    simp
  · simp

open Classical in
/-- With no supercritical block, the nullity of I − N counts the critical blocks. -/
theorem distanceNullspace_sigma_finrank_of_no_super
    (v : (i : κ) → ι i → E) (hcross : UnitCrossDistances v)
    (hsep : ∀ i (p q : ι i), p ≠ q → 1 ≤ ‖v i p - v i q‖)
    (hcon : ∀ i, PositiveConnected (noncontactMatrix (v i)))
    (lam : κ → ℝ) (y : (i : κ) → ι i → ℝ)
    (hy : ∀ i p, 0 < y i p) (he : ∀ i, RowEigen (noncontactMatrix (v i)) (y i) (lam i))
    (hbound : ∀ i (x : ι i → ℝ), matrixQuadratic (noncontactMatrix (v i)) x ≤
      lam i * (∑ p, x p ^ 2)) (hle : ∀ i, lam i ≤ 1) :
    finrank ℝ (distanceNullspace (Sigma.uncurry v)) =
      (Finset.univ.filter fun i => lam i = 1).card := by
  rw [distanceNullspace_sigma_finrank v hcross]
  calc
    _ = ∑ i, (if lam i = 1 then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : lam i = 1
      · rw [if_pos hi]
        apply distanceNullspace_finrank_of_critical (v i) (hsep i) (hcon i) (y i) (hy i)
        simpa only [hi] using he i
      · rw [if_neg hi]
        exact distanceNullspace_finrank_of_subcritical (v i) (lam i)
          (lt_of_le_of_ne (hle i) hi) (hbound i)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

open Classical in
/-- Lemma 2(b) on sigma-indexed components. Both the sum-zero kernel and the
affine relation space have dimension a − 1, truncated at zero. -/
theorem affineRelation_sigma_finrank_of_no_super
    (v : (i : κ) → ι i → E) (hcross : UnitCrossDistances v)
    (hsep : ∀ i (p q : ι i), p ≠ q → 1 ≤ ‖v i p - v i q‖)
    (hcon : ∀ i, PositiveConnected (noncontactMatrix (v i)))
    (lam : κ → ℝ) (y : (i : κ) → ι i → ℝ)
    (hy : ∀ i p, 0 < y i p) (he : ∀ i, RowEigen (noncontactMatrix (v i)) (y i) (lam i))
    (hbound : ∀ i (x : ι i → ℝ), matrixQuadratic (noncontactMatrix (v i)) x ≤
      lam i * (∑ p, x p ^ 2)) (hle : ∀ i, lam i ≤ 1) :
    finrank ℝ (LinearMap.ker (affineRelationMap (Sigma.uncurry v))) =
      (Finset.univ.filter fun i => lam i = 1).card - 1 := by
  have hnull := distanceNullspace_sigma_finrank_of_no_super v hcross hsep hcon lam y hy he hbound hle
  have hpos (x : Sigma ι → ℝ) : 0 ≤ distanceBilinear (Sigma.uncurry v) x x := by
    rw [distanceBilinear_sigma_self v hcross]
    apply Finset.sum_nonneg
    intro i _
    rw [distanceBilinear_eq_sum_sq_sub_noncontact]
    apply sub_nonneg.mpr
    exact (hbound i _).trans (mul_le_of_le_one_left
      (Finset.sum_nonneg fun p _ => sq_nonneg (x ⟨i, p⟩)) (hle i))
  rw [(affineRelation_equiv_sumZero_of_nonneg (Sigma.uncurry v) hpos).finrank_eq,
    distanceNullspaceSum_finrank_ker, hnull]
  intro ha
  rw [hnull] at ha
  obtain ⟨i, hi⟩ := Finset.card_pos.mp ha
  have hcritical : lam i = 1 := (Finset.mem_filter.mp hi).2
  have hyker : y i ∈ distanceNullspace (v i) := by
    rw [distanceNullspace_eq_span_of_critical (v i) (hsep i) (hcon i) (y i) (hy i)
      (by simpa only [hcritical] using he i)]
    exact Submodule.subset_span (Set.mem_singleton (y i))
  refine ⟨(distanceNullspace_sigma_equiv v hcross).symm (Pi.single i ⟨y i, hyker⟩), ?_⟩
  rw [distanceNullspaceSum_sigma_extend]
  exact (Finset.sum_pos (fun p _ => hy i p) Finset.univ_nonempty).ne'

/-- Lemma 2(c) on sigma-indexed components with a supercritical block. -/
theorem affineRelation_sigma_finrank_le_of_super
    (v : (i : κ) → ι i → E) (hcross : UnitCrossDistances v)
    (hsep : ∀ i (p q : ι i), p ≠ q → 1 ≤ ‖v i p - v i q‖)
    (hcon : ∀ i, PositiveConnected (noncontactMatrix (v i)))
    (i : κ) (lam : ℝ) (x : ι i → ℝ) (hlam : 1 < lam) (hx : ∃ p, x p ≠ 0)
    (he : RowEigen (noncontactMatrix (v i)) x lam) :
    finrank ℝ (LinearMap.ker (affineRelationMap (Sigma.uncurry v))) ≤
      finrank ℝ (distanceNullspace (v i)) + 1 := by
  classical
  have hdim := affineRelation_finrank_le_distanceNullspace_add_one (Sigma.uncurry v)
  rw [distanceNullspace_sigma_finrank v hcross] at hdim
  have hother (j : κ) (hji : j ≠ i) : finrank ℝ (distanceNullspace (v j)) = 0 := by
    obtain ⟨tau, z, htau, hz, hez, hbound⟩ :=
      subcritical_of_contact_blocks (v i) (v j) (hsep i) (hsep j) (hcon i) (hcon j)
        (hcross i j (Ne.symm hji)) lam x hlam hx he
    exact distanceNullspace_finrank_of_subcritical (v j) tau htau hbound
  rw [Finset.sum_eq_single i (fun j _ hji => hother j hji)
    (fun hi => (hi (Finset.mem_univ i)).elim)] at hdim
  exact hdim

end Classification

end Erdos1084

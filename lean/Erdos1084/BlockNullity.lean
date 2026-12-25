module

public import Erdos1084.BlockClassification

@[expose] public section

/-! The kernel of I − N on a single block for Lemma 2(b) and (c). -/
namespace Erdos1084

open scoped Finset
open Module (finrank)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear kernel of the matrix I − N on the given points. -/
noncomputable def distanceNullspace (v : ι → E) : Submodule ℝ (ι → ℝ) := by
  classical
  exact LinearMap.ker (distanceKernel v).toLin'

lemma mem_distanceNullspace_iff (v : ι → E) (x : ι → ℝ) :
    x ∈ distanceNullspace v ↔ ∀ p, ∑ q, distanceKernel v p q * x q = 0 := by
  classical
  rw [distanceNullspace, LinearMap.mem_ker, Matrix.toLin'_apply]
  change ((fun p => ∑ q, distanceKernel v p q * x q) = 0) ↔ _
  exact ⟨fun h p => congrFun h p, fun h => funext h⟩

/-- A global Rayleigh bound below one forces the kernel of I − N to be zero. -/
theorem distanceNullspace_eq_bot_of_subcritical (v : ι → E) (lam : ℝ) (hlam : lam < 1)
    (hbound : ∀ x : ι → ℝ, matrixQuadratic (noncontactMatrix v) x ≤ lam * (∑ p, x p ^ 2)) :
    distanceNullspace v = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hxne
  have hpos := distanceBilinear_pos_of_subcritical v lam hlam hbound x hxne
  have hrow := (mem_distanceNullspace_iff v x).mp hx
  have hzero : distanceBilinear v x x = 0 := by
    simp only [distanceBilinear_self, hrow, mul_zero, Finset.sum_const_zero]
  exact (ne_of_gt hpos) hzero

/-- The kernel of I − N on a critical connected block is spanned by its positive eigenvector. -/
theorem distanceNullspace_eq_span_of_critical [Nonempty ι] (v : ι → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (hcon : PositiveConnected (noncontactMatrix v))
    (y : ι → ℝ) (hy : ∀ p, 0 < y p) (he : RowEigen (noncontactMatrix v) y 1) :
    distanceNullspace v = Submodule.span ℝ {y} := by
  have hyker : y ∈ distanceNullspace v := by
    apply (mem_distanceNullspace_iff v y).mpr
    intro p
    simpa only [sub_self, zero_mul] using distanceKernel_eigen_of_noncontact v y 1 he p
  apply le_antisymm
  · intro x hx
    have hex : RowEigen (noncontactMatrix v) x 1 := by
      intro p
      have hrow := (mem_distanceNullspace_iff v x).mp hx p
      rw [distanceKernel_row_eq_sub_noncontact] at hrow
      simpa only [one_mul] using (sub_eq_zero.mp hrow).symm
    obtain ⟨t, ht⟩ := positive_eigen_simple (noncontactMatrix v) y x 1
      (noncontactMatrix_nonneg_of_separated v hsep) hy hcon he hex
    have hx_eq : x = t • y := funext ht
    rw [hx_eq]
    exact (Submodule.span ℝ {y}).smul_mem t (Submodule.subset_span (Set.mem_singleton y))
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyker)

theorem distanceNullspace_finrank_of_subcritical (v : ι → E) (lam : ℝ) (hlam : lam < 1)
    (hbound : ∀ x : ι → ℝ, matrixQuadratic (noncontactMatrix v) x ≤ lam * (∑ p, x p ^ 2)) :
    finrank ℝ (distanceNullspace v) = 0 := by
  simp [distanceNullspace_eq_bot_of_subcritical v lam hlam hbound]

theorem distanceNullspace_finrank_of_critical [Nonempty ι] (v : ι → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (hcon : PositiveConnected (noncontactMatrix v))
    (y : ι → ℝ) (hy : ∀ p, 0 < y p) (he : RowEigen (noncontactMatrix v) y 1) :
    finrank ℝ (distanceNullspace v) = 1 := by
  obtain ⟨p⟩ := ‹Nonempty ι›
  have hyne : y ≠ 0 := fun h => (hy p).ne' (congrFun h p)
  rw [distanceNullspace_eq_span_of_critical v hsep hcon y hy he]
  apply finrank_span_singleton
  exact hyne

/-- The maximal eigenvalue of a connected separated block determines its nullspace
and nullity in the subcritical and critical cases. -/
theorem noncontactMatrix_maximal_eigen_nullity [Nonempty ι] (v : ι → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (hcon : PositiveConnected (noncontactMatrix v)) :
    ∃ (lam : ℝ) (y : ι → ℝ), (∀ p, 0 < y p) ∧ RowEigen (noncontactMatrix v) y lam ∧
      (∀ x : ι → ℝ, matrixQuadratic (noncontactMatrix v) x ≤ lam * (∑ p, x p ^ 2)) ∧
      (lam < 1 → distanceNullspace v = ⊥ ∧ finrank ℝ (distanceNullspace v) = 0) ∧
      (lam = 1 → distanceNullspace v = Submodule.span ℝ {y} ∧ finrank ℝ (distanceNullspace v) = 1) := by
  obtain ⟨lam, y, hy, he, hbound⟩ := noncontactMatrix_maximal_eigen_rayleigh v hsep hcon
  refine ⟨lam, y, hy, he, hbound, ?_, ?_⟩
  · intro hlam
    exact ⟨distanceNullspace_eq_bot_of_subcritical v lam hlam hbound,
      distanceNullspace_finrank_of_subcritical v lam hlam hbound⟩
  · intro hlam
    subst lam
    exact ⟨distanceNullspace_eq_span_of_critical v hsep hcon y hy he,
      distanceNullspace_finrank_of_critical v hsep hcon y hy he⟩

end Erdos1084

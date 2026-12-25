module

public import Erdos1084.Perron

@[expose] public section

/-! Rayleigh maximization for a real symmetric nonnegative matrix. Entrywise
absolute values cannot decrease the form and preserve the Euclidean norm,
so a maximizer can be chosen nonnegative. Combined with Perron.lean this gives
positive, simple maximal eigenvectors for connected blocks. -/
namespace Erdos1084

open scoped Finset
open Matrix WithLp Metric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matrixQuadratic (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ p, ∑ q, M p q * (x p * x q)

lemma matrixQuadratic_abs (M : Matrix ι ι ℝ) (x : ι → ℝ)
    (hM : ∀ p q, 0 ≤ M p q) :
    matrixQuadratic M x ≤ matrixQuadratic M (fun p => |x p|) := by
  unfold matrixQuadratic
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro q _
  apply mul_le_mul_of_nonneg_left _ (hM p q)
  simpa only [abs_mul] using le_abs_self (x p * x q)

/-- The continuous quadratic form of the matrix agrees with the coordinate sum. -/
lemma matrix_rayleigh_form (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (x : EuclideanSpace ℝ ι) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).toSelfAdjoint.val.reApplyInnerSelf x =
      matrixQuadratic M (fun p => x p) := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply]
  change RCLike.re (inner ℝ (M.toEuclideanLin x) x) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, star_trivial, RCLike.re_to_real]
  unfold matrixQuadratic
  unfold dotProduct Matrix.mulVec
  apply Finset.sum_congr rfl
  intro p _
  change x p * (∑ q, M p q * x q) = ∑ q, M p q * (x p * x q)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- A nonnegative eigenvector exists at a maximum of the Rayleigh form. -/
theorem nonnegative_maximal_eigen [Nonempty ι] (M : Matrix ι ι ℝ)
    (hs : M.IsHermitian) (hM : ∀ p q, 0 ≤ M p q) :
    ∃ (lam : ℝ) (y : ι → ℝ), (∃ p, y p ≠ 0) ∧ (∀ p, 0 ≤ y p) ∧ RowEigen M y lam := by
  classical
  let E := EuclideanSpace ℝ ι
  let T := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hs).toSelfAdjoint
  obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 := exists_ne 0
  have hcompact : IsCompact (sphere (0 : E) ‖v‖) := isCompact_sphere _ _
  have hne : (sphere (0 : E) ‖v‖).Nonempty := ⟨v, by simp⟩
  obtain ⟨x, hx, hm⟩ := hcompact.exists_isMaxOn hne T.val.reApplyInnerSelf_continuous.continuousOn
  let y : E := toLp 2 (fun p => |x p|)
  have hnorm : ‖y‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [y, sq_abs]
  have hxnorm : ‖x‖ = ‖v‖ := by simpa using hx
  have hynorm : ‖y‖ = ‖v‖ := hnorm.trans hxnorm
  have hy : y ∈ sphere (0 : E) ‖v‖ := by simpa using hynorm
  have hyne : y ≠ 0 := by
    intro h
    have hz : ‖v‖ = 0 := by simpa [h] using hynorm.symm
    exact hv (norm_eq_zero.mp hz)
  have habs : T.val.reApplyInnerSelf x ≤ T.val.reApplyInnerSelf y := by
    change (Matrix.isSymmetric_toEuclideanLin_iff.mpr hs).toSelfAdjoint.val.reApplyInnerSelf x ≤
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hs).toSelfAdjoint.val.reApplyInnerSelf y
    rw [matrix_rayleigh_form M hs x, matrix_rayleigh_form M hs y]
    simpa [y] using matrixQuadratic_abs M (fun p => x p) hM
  have hm' : IsMaxOn T.val.reApplyInnerSelf (sphere (0 : E) ‖y‖) y := by
    rw [hynorm]
    intro z hz
    exact (hm hz).trans habs
  have he := T.prop.hasEigenvector_of_isMaxOn hyne hm'
  let lam : ℝ := ⨆ z : {z : E // z ≠ 0}, T.val.rayleighQuotient z
  have hvec : M.toEuclideanLin y = lam • y := Module.End.mem_eigenspace_iff.mp he.1
  refine ⟨lam, fun p => y p, ?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    apply hyne
    ext p
    simpa using h p
  · intro p
    exact abs_nonneg (x p)
  · intro p
    have hp := congrArg (fun w : E => w p) hvec
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hp

end Erdos1084

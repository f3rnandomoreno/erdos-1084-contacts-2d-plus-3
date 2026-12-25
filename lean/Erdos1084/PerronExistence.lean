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

/-- A nonzero nonnegative eigenvector attains the global Rayleigh bound. -/
theorem nonnegative_maximal_eigen_rayleigh [Nonempty ι] (M : Matrix ι ι ℝ)
    (hs : M.IsHermitian) (hM : ∀ p q, 0 ≤ M p q) :
    ∃ (lam : ℝ) (y : ι → ℝ), (∃ p, y p ≠ 0) ∧ (∀ p, 0 ≤ y p) ∧ RowEigen M y lam ∧
      ∀ z : ι → ℝ, matrixQuadratic M z ≤ lam * (∑ p, (z p) ^ 2) := by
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
  have hrow : RowEigen M (fun p => y p) lam := by
    intro p
    have hp := congrArg (fun w : E => w p) hvec
    change (∑ q, M p q * y q) = lam * y p at hp
    exact hp
  have hvalue : T.val.reApplyInnerSelf y = lam * ‖y‖ ^ 2 := by
    change (Matrix.isSymmetric_toEuclideanLin_iff.mpr hs).toSelfAdjoint.val.reApplyInnerSelf y = _
    rw [matrix_rayleigh_form M hs y, EuclideanSpace.real_norm_sq_eq]
    unfold matrixQuadratic
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    calc
      (∑ q, M p q * (y p * y q)) = y p * (∑ q, M p q * y q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = lam * (y p) ^ 2 := by
        rw [hrow p]
        ring
  refine ⟨lam, fun p => y p, ?_, ?_, hrow, ?_⟩
  · by_contra h
    push_neg at h
    apply hyne
    ext p
    simpa using h p
  · intro p
    exact abs_nonneg (x p)
  · intro z
    let w : E := toLp 2 z
    by_cases hw : w = 0
    · have hz (p : ι) : z p = 0 := by
        change w p = (0 : E) p
        exact congrArg (fun u : E => u p) hw
      simp [matrixQuadratic, hz]
    · let c : ℝ := ‖y‖ / ‖w‖
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hc : 0 < c := div_pos (norm_pos_iff.mpr hyne) hwpos
      have hnorm_scaled : ‖c • w‖ = ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.le]
        exact div_mul_cancel₀ _ hwpos.ne'
      have hmem : c • w ∈ sphere (0 : E) ‖y‖ := by simpa using hnorm_scaled
      have hbound : matrixQuadratic M (fun p => c * z p) ≤ lam * ‖c • w‖ ^ 2 := by
        calc
          matrixQuadratic M (fun p => c * z p) = T.val.reApplyInnerSelf (c • w) :=
            (matrix_rayleigh_form M hs (c • w)).symm
          _ ≤ T.val.reApplyInnerSelf y := hm' hmem
          _ = lam * ‖c • w‖ ^ 2 := by rw [hnorm_scaled, hvalue]
      have hquadratic_scaled :
          matrixQuadratic M (fun p => c * z p) = c ^ 2 * matrixQuadratic M z := by
        unfold matrixQuadratic
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      rw [hquadratic_scaled, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.le, mul_pow,
        EuclideanSpace.real_norm_sq_eq, mul_left_comm lam (c ^ 2)] at hbound
      apply le_of_not_gt
      intro hlt
      exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left hlt (pow_pos hc 2))

/-- A nonnegative eigenvector exists at a maximum of the Rayleigh form. -/
theorem nonnegative_maximal_eigen [Nonempty ι] (M : Matrix ι ι ℝ)
    (hs : M.IsHermitian) (hM : ∀ p q, 0 ≤ M p q) :
    ∃ (lam : ℝ) (y : ι → ℝ), (∃ p, y p ≠ 0) ∧ (∀ p, 0 ≤ y p) ∧ RowEigen M y lam := by
  obtain ⟨lam, y, hne, hy, he, _⟩ := nonnegative_maximal_eigen_rayleigh M hs hM
  exact ⟨lam, y, hne, hy, he⟩

/-- For a connected block, the eigenvector attaining the global Rayleigh bound is positive. -/
theorem positive_maximal_eigen_rayleigh [Nonempty ι] (M : Matrix ι ι ℝ)
    (hs : M.IsHermitian) (hM : ∀ p q, 0 ≤ M p q) (hcon : PositiveConnected M) :
    ∃ (lam : ℝ) (y : ι → ℝ), (∀ p, 0 < y p) ∧ RowEigen M y lam ∧
      ∀ z : ι → ℝ, matrixQuadratic M z ≤ lam * (∑ p, (z p) ^ 2) := by
  obtain ⟨lam, y, hne, hy, he, hbound⟩ := nonnegative_maximal_eigen_rayleigh M hs hM
  exact ⟨lam, y, nonnegative_eigen_positive M y lam hM hy hcon he hne, he, hbound⟩

end Erdos1084

module

public import Erdos1084.Spectral
public import Erdos1084.PerronExistence

@[expose] public section

/-! The Rayleigh bound and the classification of contact-separated blocks
in Lemma 2(a) of the manuscript. -/
namespace Erdos1084

open scoped Finset

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Separation makes the noncontact matrix entrywise nonnegative. -/
lemma noncontactMatrix_nonneg_of_separated (v : ι → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) : ∀ p q, 0 ≤ noncontactMatrix v p q := by
  classical
  intro p q
  by_cases hpq : p = q
  · simp [noncontactMatrix, hpq]
  · have hdist := hsep p q hpq
    have hsq : (1 : ℝ) ≤ ‖v p - v q‖ ^ 2 := by
      simpa only [one_mul, pow_two] using
        mul_le_mul hdist hdist zero_le_one (norm_nonneg (v p - v q))
    simpa only [noncontactMatrix, if_neg hpq] using sub_nonneg.mpr hsq

/-- A connected separated block has a positive eigenvector attaining the global Rayleigh bound. -/
theorem noncontactMatrix_maximal_eigen_rayleigh [Nonempty ι] (v : ι → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (hcon : PositiveConnected (noncontactMatrix v)) :
    ∃ (lam : ℝ) (y : ι → ℝ), (∀ p, 0 < y p) ∧ RowEigen (noncontactMatrix v) y lam ∧
      ∀ x : ι → ℝ, matrixQuadratic (noncontactMatrix v) x ≤ lam * (∑ p, x p ^ 2) := by
  classical
  apply positive_maximal_eigen_rayleigh (noncontactMatrix v) _
    (noncontactMatrix_nonneg_of_separated v hsep) hcon
  change (noncontactMatrix v).conjTranspose = noncontactMatrix v
  ext p q
  change star (noncontactMatrix v q p) = noncontactMatrix v p q
  rw [star_trivial]
  by_cases hpq : p = q
  · subst q
    rfl
  · simp only [noncontactMatrix, if_neg hpq, if_neg (Ne.symm hpq)]
    rw [norm_sub_rev (v q) (v p)]

lemma distanceKernel_row_eq_sub_noncontact (v : ι → E) (x : ι → ℝ) (p : ι) :
    (∑ q, distanceKernel v p q * x q) = x p - ∑ q, noncontactMatrix v p q * x q := by
  classical
  have hdiag : (∑ q, (1 : Matrix ι ι ℝ) p q * x q) = x p := by
    rw [Finset.sum_eq_single p]
    · simp [Matrix.one_apply]
    · intro q _ hqp
      simp [Matrix.one_apply, Ne.symm hqp, hqp]
    · simp
  rw [distanceKernel_eq]
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hdiag]

/-- The quadratic form of I − N is the squared coordinate norm minus the form of N. -/
lemma distanceBilinear_eq_sum_sq_sub_noncontact (v : ι → E) (x : ι → ℝ) :
    distanceBilinear v x x = (∑ p, x p ^ 2) - matrixQuadratic (noncontactMatrix v) x := by
  have hrow (p : ι) : x p * (∑ q, noncontactMatrix v p q * x q) =
      ∑ q, noncontactMatrix v p q * (x p * x q) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [distanceBilinear_self]
  simp only [distanceKernel_row_eq_sub_noncontact, mul_sub, Finset.sum_sub_distrib, hrow,
    pow_two, matrixQuadratic]

lemma distanceKernel_eigen_of_noncontact (v : ι → E) (x : ι → ℝ) (lam : ℝ)
    (he : RowEigen (noncontactMatrix v) x lam) : RowEigen (distanceKernel v) x (1 - lam) := by
  intro p
  rw [distanceKernel_row_eq_sub_noncontact, he p]
  ring

/-- With contact distances across the two blocks, row eigenvectors of I − N at the
same eigenvalue combine on the disjoint union. Either vector can be zero. -/
lemma distanceKernel_sum_eigen (v : ι → E) (w : κ → E) (x : ι → ℝ) (y : κ → ℝ) (lam : ℝ)
    (hcross : ∀ p q, ‖v p - w q‖ = 1)
    (hx : RowEigen (distanceKernel v) x lam) (hy : RowEigen (distanceKernel w) y lam) :
    RowEigen (distanceKernel (Sum.elim v w)) (Sum.elim x y) lam := by
  have hlr (p : ι) (q : κ) :
      distanceKernel (Sum.elim v w) (Sum.inl p) (Sum.inr q) = 0 := by
    change 1 - ‖v p - w q‖ ^ 2 = 0
    simp [hcross p q]
  have hrl (q : κ) (p : ι) :
      distanceKernel (Sum.elim v w) (Sum.inr q) (Sum.inl p) = 0 := by
    change 1 - ‖w q - v p‖ ^ 2 = 0
    rw [norm_sub_rev (w q) (v p), hcross p q]
    simp
  intro p
  rw [Fintype.sum_sum_type]
  cases p with
  | inl p =>
    change (∑ q, distanceKernel v p q * x q) +
      (∑ q : κ, distanceKernel (Sum.elim v w) (Sum.inl p) (Sum.inr q) * y q) = lam * x p
    simp only [hlr, zero_mul, Finset.sum_const_zero, add_zero, hx p]
  | inr p =>
    change (∑ q : ι, distanceKernel (Sum.elim v w) (Sum.inr p) (Sum.inl q) * x q) +
      (∑ q, distanceKernel w p q * y q) = lam * y p
    simp only [hrl, zero_mul, Finset.sum_const_zero, zero_add, hy p]

lemma sum_sq_pos_of_exists_ne_zero (x : ι → ℝ) (hx : ∃ p, x p ≠ 0) :
    0 < ∑ p, x p ^ 2 := by
  classical
  obtain ⟨p, hp⟩ := hx
  have hp_sq : 0 < x p ^ 2 := by
    simpa only [sq_abs] using pow_pos (abs_pos.mpr hp) 2
  exact hp_sq.trans_le (Finset.single_le_sum (fun q _ => sq_nonneg (x q)) (Finset.mem_univ p))

/-- If the global Rayleigh bound is below one, the form of I − N is positive definite. -/
theorem distanceBilinear_pos_of_subcritical (v : ι → E) (lam : ℝ) (hlam : lam < 1)
    (hbound : ∀ x : ι → ℝ, matrixQuadratic (noncontactMatrix v) x ≤ lam * (∑ p, x p ^ 2))
    (x : ι → ℝ) (hx : x ≠ 0) : 0 < distanceBilinear v x x := by
  have hxne : ∃ p, x p ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hpos := mul_pos (sub_pos.mpr hlam) (sum_sq_pos_of_exists_ne_zero x hxne)
  rw [sub_mul, one_mul] at hpos
  rw [distanceBilinear_eq_sum_sq_sub_noncontact]
  exact hpos.trans_le (sub_le_sub_left (hbound x) _)

/-- If two connected blocks have unit cross distances and the first has an eigenvalue
above one, the second has a positive maximal eigenvector with eigenvalue below one. -/
theorem subcritical_of_contact_blocks [Nonempty ι] [Nonempty κ] (v : ι → E) (w : κ → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (hw : ∀ p q, p ≠ q → 1 ≤ ‖w p - w q‖)
    (hconv : PositiveConnected (noncontactMatrix v)) (hconw : PositiveConnected (noncontactMatrix w))
    (hcross : ∀ p q, ‖v p - w q‖ = 1)
    (lam : ℝ) (x : ι → ℝ) (hlam : 1 < lam) (hx : ∃ p, x p ≠ 0)
    (he : RowEigen (noncontactMatrix v) x lam) :
    ∃ (tau : ℝ) (z : κ → ℝ), tau < 1 ∧ (∀ p, 0 < z p) ∧ RowEigen (noncontactMatrix w) z tau ∧
      ∀ u : κ → ℝ, matrixQuadratic (noncontactMatrix w) u ≤ tau * (∑ p, u p ^ 2) := by
  classical
  obtain ⟨rho, y, hy, hey, hbound_y⟩ := noncontactMatrix_maximal_eigen_rayleigh v hv hconv
  obtain ⟨tau, z, hz, hez, hbound_z⟩ := noncontactMatrix_maximal_eigen_rayleigh w hw hconw
  have hxval := distanceBilinear_eigen v x (1 - lam) (distanceKernel_eigen_of_noncontact v x lam he)
  rw [distanceBilinear_eq_sum_sq_sub_noncontact, sub_mul, one_mul] at hxval
  have hxquad : matrixQuadratic (noncontactMatrix v) x = lam * (∑ p, x p ^ 2) := by
    linarith only [hxval]
  have hle : lam ≤ rho := by
    have hsq := sum_sq_pos_of_exists_ne_zero x hx
    have hquad := hbound_y x
    rw [hxquad] at hquad
    exact le_of_not_gt fun hlt => (not_lt_of_ge hquad) (mul_lt_mul_of_pos_right hlt hsq)
  have hsuper : 1 < rho := hlam.trans_le hle
  let points : ι ⊕ κ → E := Sum.elim v w
  let yExt : ι ⊕ κ → ℝ := Sum.elim y 0
  let zExt : ι ⊕ κ → ℝ := Sum.elim 0 z
  have heyExt : RowEigen (distanceKernel points) yExt (1 - rho) :=
    distanceKernel_sum_eigen v w y 0 (1 - rho) hcross
      (distanceKernel_eigen_of_noncontact v y rho hey) (by intro p; simp)
  have hezExt : RowEigen (distanceKernel points) zExt (1 - tau) :=
    distanceKernel_sum_eigen v w 0 z (1 - tau) hcross
      (by intro p; simp) (distanceKernel_eigen_of_noncontact w z tau hez)
  have hySum : 0 < ∑ p, yExt p := by
    rw [Fintype.sum_sum_type]
    change 0 < (∑ p, y p) + ∑ _ : κ, (0 : ℝ)
    simpa using (Finset.sum_pos (fun p _ => hy p) Finset.univ_nonempty)
  have hzSum : 0 < ∑ p, zExt p := by
    rw [Fintype.sum_sum_type]
    change 0 < (∑ _ : ι, (0 : ℝ)) + ∑ p, z p
    simpa using (Finset.sum_pos (fun p _ => hz p) Finset.univ_nonempty)
  have hsupport : ∀ p q, yExt p ≠ 0 → zExt q ≠ 0 → ‖points p - points q‖ = 1 := by
    intro p q hp hq
    cases p with
    | inl p =>
      cases q with
      | inl q => exact (hq rfl).elim
      | inr q => exact hcross p q
    | inr p => exact (hp rfl).elim
  have hyne : ∃ p, yExt p ≠ 0 := by
    obtain ⟨p⟩ := ‹Nonempty ι›
    exact ⟨Sum.inl p, (hy p).ne'⟩
  have hneg : distanceBilinear points yExt yExt < 0 := by
    rw [distanceBilinear_eigen points yExt (1 - rho) heyExt]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hsuper) (sum_sq_pos_of_exists_ne_zero yExt hyne)
  refine ⟨tau, z, ?_, hz, hez, hbound_z⟩
  apply lt_of_not_ge
  intro hge
  apply no_two_nonpositive_blocks points yExt zExt hySum hzSum hsupport hneg
  rw [distanceBilinear_eigen points zExt (1 - tau) hezExt]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge)
    (Finset.sum_nonneg fun p _ => sq_nonneg (zExt p))

end Erdos1084

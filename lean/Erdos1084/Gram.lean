module

public import Erdos1084.Statements

@[expose] public section

/-! The squared-distance identity in Lemma 2 of the manuscript. This result is
valid in any real inner-product space, without the separation hypothesis. -/
namespace Erdos1084

open scoped Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Entries of I − N, where N has zero diagonal and squared distance minus one
away from the diagonal. -/
noncomputable def distanceKernel (v : ι → E) : Matrix ι ι ℝ :=
  fun p q => 1 - ‖v p - v q‖ ^ 2

/-- The noncontact matrix, with its prescribed zero diagonal. -/
noncomputable def noncontactMatrix (v : ι → E) : Matrix ι ι ℝ := by
  classical
  exact fun p q => if p = q then 0 else ‖v p - v q‖ ^ 2 - 1

lemma distanceKernel_eq (v : ι → E) [DecidableEq ι] :
    distanceKernel v = (1 : Matrix ι ι ℝ) - noncontactMatrix v := by
  ext p q
  by_cases h : p = q
  · subst q
    simp [distanceKernel, noncontactMatrix]
  · simp [distanceKernel, noncontactMatrix, Matrix.one_apply, h]

/-- Expansion of one row against a vector whose coordinates sum to zero. -/
lemma distanceKernel_row (v : ι → E) (x : ι → ℝ) (hx : ∑ q, x q = 0) (p : ι) :
    ∑ q, distanceKernel v p q * x q =
      2 * inner ℝ (v p) (∑ q, x q • v q) - ∑ q, x q * ‖v q‖ ^ 2 := by
  have e : ∀ q : ι, distanceKernel v p q * x q =
      x q * (1 - ‖v p‖ ^ 2) + 2 * inner ℝ (v p) (x q • v q) - x q * ‖v q‖ ^ 2 := by
    intro q
    rw [distanceKernel, norm_sub_sq_real, real_inner_smul_right]
    ring
  rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← inner_sum, hx]
  simp

/-- Equation (form) of the manuscript: the quadratic form on the sum-zero hyperplane. -/
theorem distanceKernel_quadratic (v : ι → E) (x : ι → ℝ) (hx : ∑ q, x q = 0) :
    ∑ p, x p * (∑ q, distanceKernel v p q * x q) = 2 * ‖∑ q, x q • v q‖ ^ 2 := by
  let w : E := ∑ q, x q • v q
  let c : ℝ := ∑ q, x q * ‖v q‖ ^ 2
  have hrow : ∀ p : ι, (∑ q, distanceKernel v p q * x q) = 2 * inner ℝ (v p) w - c :=
    fun p => distanceKernel_row v x hx p
  have e : ∀ p : ι, x p * (2 * inner ℝ (v p) w - c) =
      2 * inner ℝ (x p • v p) w - x p * c := by
    intro p
    rw [real_inner_smul_left]
    ring
  calc
    _ = ∑ p, x p * (2 * inner ℝ (v p) w - c) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [hrow p]
    _ = ∑ p, (2 * inner ℝ (x p • v p) w - x p * c) := Finset.sum_congr rfl fun p _ => e p
    _ = 2 * inner ℝ w w := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hx, zero_mul, sub_zero, ← sum_inner]
    _ = _ := by rw [real_inner_self_eq_norm_sq]

/-- Positivity on the hyperplane required by the spectral argument. -/
theorem distanceKernel_nonneg (v : ι → E) (x : ι → ℝ) (hx : ∑ q, x q = 0) :
    0 ≤ ∑ p, x p * (∑ q, distanceKernel v p q * x q) := by
  rw [distanceKernel_quadratic v x hx]
  positivity

end Erdos1084

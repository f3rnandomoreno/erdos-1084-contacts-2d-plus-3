module

public import Erdos1084.Gram

@[expose] public section

/-! Spectral component exclusion (part (a) of Lemma 2 in the manuscript).
The proof works at the level of weighted vectors; positive Perron eigenvectors
of connected nonnegative blocks must still be provided by a separate theorem. -/
namespace Erdos1084

open scoped Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def distanceBilinear (v : ι → E) (x y : ι → ℝ) : ℝ :=
  ∑ p, ∑ q, x p * distanceKernel v p q * y q

lemma distanceBilinear_self (v : ι → E) (x : ι → ℝ) :
    distanceBilinear v x x = ∑ p, x p * (∑ q, distanceKernel v p q * x q) := by
  unfold distanceBilinear
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

lemma distanceBilinear_nonneg (v : ι → E) (x : ι → ℝ) (hx : ∑ q, x q = 0) :
    0 ≤ distanceBilinear v x x := by
  rw [distanceBilinear_self]
  exact distanceKernel_nonneg v x hx

lemma distanceBilinear_combination (v : ι → E) (y z : ι → ℝ) (a b : ℝ) :
    distanceBilinear v (fun p => b * y p - a * z p) (fun p => b * y p - a * z p) =
      b^2 * distanceBilinear v y y - a*b * distanceBilinear v y z -
      a*b * distanceBilinear v z y + a^2 * distanceBilinear v z z := by
  unfold distanceBilinear
  have h : ∀ p q : ι,
    (b*y p-a*z p)*distanceKernel v p q*(b*y q-a*z q) =
      b^2*(y p*distanceKernel v p q*y q) - a*b*(y p*distanceKernel v p q*z q) -
      a*b*(z p*distanceKernel v p q*y q) + a^2*(z p*distanceKernel v p q*z q) := by
    intro p q
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The cross term vanishes when every pair of nonzero coordinates has distance one. -/
lemma distanceBilinear_cross_zero (v : ι → E) (y z : ι → ℝ)
    (h : ∀ p q, y p ≠ 0 → z q ≠ 0 → ‖v p - v q‖ = 1) :
    distanceBilinear v y z = 0 := by
  unfold distanceBilinear
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro q _
  by_cases hp : y p = 0
  · simp [hp]
  by_cases hq : z q = 0
  · simp [hq]
  simp [distanceKernel, h p q hp hq]

/-- Positive-sum vectors in separated blocks cannot have one strictly negative
and the other nonpositive quadratic value. -/
theorem no_two_nonpositive_blocks (v : ι → E) (y z : ι → ℝ)
    (hy : 0 < ∑ p, y p) (hz : 0 < ∑ p, z p)
    (hcross : ∀ p q, y p ≠ 0 → z q ≠ 0 → ‖v p - v q‖ = 1)
    (hneg : distanceBilinear v y y < 0) (hnonpos : distanceBilinear v z z ≤ 0) : False := by
  let a : ℝ := ∑ p, y p
  let b : ℝ := ∑ p, z p
  let x : ι → ℝ := fun p => b*y p-a*z p
  have hx : ∑ p, x p = 0 := by
    simp only [x, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change b*a-a*b = 0
    ring
  have h₁ := distanceBilinear_cross_zero v y z hcross
  have h₂ : distanceBilinear v z y = 0 := by
    apply distanceBilinear_cross_zero
    intro p q hp hq
    rw [norm_sub_rev]
    exact hcross q p hq hp
  have hq := distanceBilinear_nonneg v x hx
  change 0 ≤ distanceBilinear v (fun p => b*y p-a*z p) (fun p => b*y p-a*z p) at hq
  rw [distanceBilinear_combination, h₁, h₂] at hq
  simp only [mul_zero, sub_zero] at hq
  have hb : 0 < b^2 := by exact pow_pos hz _
  have hstrict : b^2 * distanceBilinear v y y < 0 := mul_neg_of_pos_of_neg hb hneg
  have hweak : a^2 * distanceBilinear v z z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hnonpos
  linarith

/-- If a block vector satisfies the eigenvector equation for I−N, its quadratic
value is the eigenvalue times the squared Euclidean length of its coordinates. -/
theorem distanceBilinear_eigen (v : ι → E) (x : ι → ℝ) (lam : ℝ)
    (h : ∀ p, ∑ q, distanceKernel v p q * x q = lam * x p) :
    distanceBilinear v x x = lam * ∑ p, x p ^ 2 := by
  rw [distanceBilinear_self]
  have he : ∀ p : ι, x p * (∑ q, distanceKernel v p q * x q) = lam * x p^2 := by
    intro p
    rw [h p]
    ring
  rw [Finset.sum_congr rfl fun p _ => he p, ← Finset.mul_sum]

end Erdos1084

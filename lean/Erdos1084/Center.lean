module

public import Erdos1084.Gram

@[expose] public section

/-! Weighted center identity and sphere lemma (Lemma 3 of the manuscript,
credited there to backlands420). The spectral existence of a positive critical
vector is a separate obligation: here its equation is an explicit hypothesis. -/
namespace Erdos1084

open scoped Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def weightedCenter (v : ι → E) (y : ι → ℝ) : E := ∑ q, y q • v q

noncomputable def centerVariance (v : ι → E) (y : ι → ℝ) : ℝ :=
  (∑ q, y q * ‖v q‖ ^ 2) - ‖weightedCenter v y‖ ^ 2

/-- Weighted squared distances split into distance from the center and variance. -/
theorem weighted_distance (v : ι → E) (y : ι → ℝ) (hy : ∑ q, y q = 1) (z : E) :
    ∑ q, y q * ‖z - v q‖ ^ 2 = ‖z - weightedCenter v y‖ ^ 2 + centerVariance v y := by
  have e : ∀ q : ι, y q * ‖z - v q‖ ^ 2 =
      y q * ‖z‖ ^ 2 + y q * ‖v q‖ ^ 2 - 2 * inner ℝ z (y q • v q) := by
    intro q
    rw [norm_sub_sq_real, real_inner_smul_right]
    ring
  rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← inner_sum, hy, one_mul]
  unfold centerVariance weightedCenter
  rw [norm_sub_sq_real]
  ring

/-- The critical row equation forces variance 1/2, hence every point is on
    the radius 1/√2 sphere. -/
theorem critical_center (v : ι → E) (y : ι → ℝ) (hy : ∑ q, y q = 1)
    (hcrit : ∀ p, ∑ q, distanceKernel v p q * y q = 0) :
    centerVariance v y = 1 / 2 ∧ ∀ p, ‖v p - weightedCenter v y‖ ^ 2 = 1 / 2 := by
  let c := weightedCenter v y
  let V := centerVariance v y
  have hrow : ∀ p, ‖v p - c‖ ^ 2 = 1 - V := by
    intro p
    have he : ∀ q : ι, distanceKernel v p q * y q = y q - y q * ‖v p - v q‖ ^ 2 := by
      intro q
      rw [distanceKernel]
      ring
    have hk := hcrit p
    rw [Finset.sum_congr rfl fun q _ => he q, Finset.sum_sub_distrib, hy,
      weighted_distance v y hy (v p)] at hk
    change 1 - (‖v p - c‖ ^ 2 + V) = 0 at hk
    linarith
  have hv := weighted_distance v y hy c
  change (∑ q, y q * ‖c - v q‖ ^ 2) = ‖c - c‖ ^ 2 + V at hv
  have he : ∀ q : ι, y q * ‖c - v q‖ ^ 2 = y q * (1 - V) := by
    intro q
    rw [norm_sub_rev, hrow q]
  rw [Finset.sum_congr rfl fun q _ => he q, ← Finset.sum_mul, hy] at hv
  simp at hv
  have hv' : V = 1 / 2 := by linarith
  refine ⟨hv', fun p => ?_⟩
  change ‖v p - c‖ ^ 2 = 1 / 2
  rw [hrow p, hv']
  norm_num

/-- All other separated points lie outside or on the critical sphere. -/
theorem critical_outside (v : ι → E) (y : ι → ℝ) (hy : ∑ q, y q = 1)
    (hpos : ∀ q, 0 < y q) (hcrit : ∀ p, ∑ q, distanceKernel v p q * y q = 0)
    (z : E) (hsep : ∀ q, 1 ≤ ‖z - v q‖) :
    1 / 2 ≤ ‖z - weightedCenter v y‖ ^ 2 := by
  have hV := (critical_center v y hy hcrit).1
  have hsum : (∑ q, y q) ≤ ∑ q, y q * ‖z - v q‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro q _
    have hsq : 1 ≤ ‖z - v q‖ ^ 2 := by nlinarith [hsep q, sq_nonneg (‖z - v q‖ - 1)]
    simpa using mul_le_mul_of_nonneg_left hsq (le_of_lt (hpos q))
  rw [hy, weighted_distance v y hy z, hV] at hsum
  linarith

/-- The equality case is precisely contact with every point of the critical set. -/
theorem critical_contact_iff (v : ι → E) (y : ι → ℝ) (hy : ∑ q, y q = 1)
    (hpos : ∀ q, 0 < y q) (hcrit : ∀ p, ∑ q, distanceKernel v p q * y q = 0)
    (z : E) (hsep : ∀ q, 1 ≤ ‖z - v q‖) :
    ‖z - weightedCenter v y‖ ^ 2 = 1 / 2 ↔ ∀ q, ‖z - v q‖ = 1 := by
  classical
  have hV := (critical_center v y hy hcrit).1
  have hdist := weighted_distance v y hy z
  rw [hV] at hdist
  constructor
  · intro h q
    have hsum : ∑ j, y j * (‖z - v j‖ ^ 2 - 1) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hy]
      linarith
    have hnon : ∀ j : ι, 0 ≤ y j * (‖z - v j‖ ^ 2 - 1) := by
      intro j
      apply mul_nonneg (le_of_lt (hpos j))
      nlinarith [hsep j, sq_nonneg (‖z - v j‖ - 1)]
    have hle : y q * (‖z - v q‖ ^ 2 - 1) ≤ ∑ j, y j * (‖z - v j‖ ^ 2 - 1) :=
      Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ q)
    rw [hsum] at hle
    have hzero : y q * (‖z - v q‖ ^ 2 - 1) = 0 := le_antisymm hle (hnon q)
    have hsq := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (hpos q))
    nlinarith [hsep q]
  · intro h
    have hsum : ∑ q, y q * ‖z - v q‖ ^ 2 = 1 := by
      simpa [h] using hy
    linarith

end Erdos1084

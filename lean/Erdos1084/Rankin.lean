module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! The finite-sum and arithmetic steps of Lemma `w` in the manuscript. -/
namespace Erdos1084

open scoped BigOperators

/-- The Rankin polynomial sum over all ordered pairs, including the diagonal.
The first and second moment bounds are hypotheses on the array of real entries. -/
theorem rankin_polynomial_bounds {ι : Type*} [Fintype ι] (γ : ι → ι → ℝ)
    (D ε : ℝ) (hε : ε ≤ 1) (hdiag : ∀ i, γ i i = 1)
    (hoff : ∀ i j, i ≠ j → -1 ≤ γ i j ∧ γ i j ≤ ε)
    (hfirst : 0 ≤ ∑ i, ∑ j, γ i j)
    (hsecond : (Fintype.card ι : ℝ) ^ 2 / D ≤ ∑ i, ∑ j, γ i j ^ 2) :
    let M : ℝ := Fintype.card ι
    M ^ 2 * (1 / D - ε) ≤ (∑ i, ∑ j, (γ i j - ε) * (γ i j + 1)) ∧
      (∑ i, ∑ j, (γ i j - ε) * (γ i j + 1)) ≤ 2 * M * (1 - ε) := by
  classical
  dsimp only
  have hpoly (x : ℝ) : (x - ε) * (x + 1) = x ^ 2 + (1 - ε) * x - ε := by ring
  constructor
  · have hsum :
        (∑ i, ∑ j, (γ i j - ε) * (γ i j + 1)) =
          (∑ i, ∑ j, γ i j ^ 2) + (1 - ε) * (∑ i, ∑ j, γ i j) -
            (Fintype.card ι : ℝ) ^ 2 * ε := by
      simp only [hpoly, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hnonneg : 0 ≤ (1 - ε) * (∑ i, ∑ j, γ i j) :=
      mul_nonneg (sub_nonneg.mpr hε) hfirst
    rw [hsum, mul_sub, mul_one_div]
    linarith only [hsecond, hnonneg]
  · calc
      (∑ i, ∑ j, (γ i j - ε) * (γ i j + 1)) ≤
          ∑ i : ι, ∑ j : ι, if j = i then 2 * (1 - ε) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases hij : i = j
        · subst j
          have hvalue : (1 - ε) * (1 + 1) = 2 * (1 - ε) := by ring
          simpa [hdiag] using hvalue.le
        · rw [ite_eq_right (show j ≠ i from fun h => hij h.symm)]
          obtain ⟨hlower, hupper⟩ := hoff i j hij
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hupper)
            (by linarith only [hlower])
      _ = 2 * (Fintype.card ι : ℝ) * (1 - ε) := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring

/-- Cancel the positive cardinality and clear denominators at `ε = 1 / (w + 1)`. -/
theorem rankin_clear_denominators (M D w : ℝ) (hM : 0 < M) (hD : 0 < D)
    (hw : 0 ≤ w)
    (h : M ^ 2 * (1 / D - 1 / (w + 1)) ≤ 2 * M * (1 - 1 / (w + 1))) :
    M * (w + 1 - D) ≤ 2 * D * w := by
  have hw' : 0 < w + 1 := by positivity
  have hcancel : M * (1 / D - 1 / (w + 1)) ≤ 2 * (1 - 1 / (w + 1)) := by
    apply (mul_le_mul_iff_right₀ hM).mp
    convert h using 1 <;> ring
  have hleft : M * (1 / D - 1 / (w + 1)) * (D * (w + 1)) = M * (w + 1 - D) := by
    field_simp [ne_of_gt hD, ne_of_gt hw']
  have hright : 2 * (1 - 1 / (w + 1)) * (D * (w + 1)) = 2 * D * w := by
    field_simp [ne_of_gt hw']
    ring
  rw [← hleft, ← hright]
  exact mul_le_mul_of_nonneg_right hcancel (mul_nonneg hD.le hw'.le)

/-- For `M = 2D + w + 1`, the cleared Rankin inequality forces `3w ≤ 2d`.
The dimension relation is given additively to avoid truncated subtraction. -/
theorem three_mul_w_le_two_mul_d_of_rankin_inequality (d w D : ℕ)
    (hD : 1 ≤ D) (hd : D + w = d + 1)
    (h : (2 * (D : ℝ) + w + 1) * ((w : ℝ) + 1 - D) ≤ 2 * (D : ℝ) * w) :
    3 * w ≤ 2 * d := by
  have hfactor : ((w : ℝ) + 1 - 2 * D) * ((w : ℝ) + 1 + D) ≤ -(2 * (D : ℝ)) := by
    nlinarith only [h]
  have hDpos : (0 : ℝ) < D := by
    exact_mod_cast (show 0 < D by omega)
  have hwD : (w : ℝ) + 1 < 2 * (D : ℝ) := by
    by_contra! hle
    have hprod := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ (w : ℝ) + 1 + D by positivity)
    linarith only [hprod, hfactor, hDpos]
  have hwDnat : w + 1 < 2 * D := by exact_mod_cast hwD
  omega

/-- The conclusion of Lemma `w` conditional on the entry and moment bounds for
the normalized Gram array. This also covers `w = 0`. -/
theorem three_mul_w_le_two_mul_d_of_gram_moments {ι : Type*} [Fintype ι]
    (γ : ι → ι → ℝ) (d w D : ℕ) (hD : 1 ≤ D) (hd : D + w = d + 1)
    (hcard : Fintype.card ι = 2 * D + w + 1)
    (hdiag : ∀ i, γ i i = 1)
    (hoff : ∀ i j, i ≠ j → -1 ≤ γ i j ∧ γ i j ≤ 1 / ((w : ℝ) + 1))
    (hfirst : 0 ≤ ∑ i, ∑ j, γ i j)
    (hsecond : (Fintype.card ι : ℝ) ^ 2 / (D : ℝ) ≤ ∑ i, ∑ j, γ i j ^ 2) :
    3 * w ≤ 2 * d := by
  have hε : 1 / ((w : ℝ) + 1) ≤ 1 := by
    have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    apply (div_le_iff₀ (show 0 < (w : ℝ) + 1 by positivity)).mpr
    linarith only [hw]
  obtain ⟨hlower, hupper⟩ := rankin_polynomial_bounds γ D _ hε hdiag hoff hfirst hsecond
  have hM : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hDpos : (0 : ℝ) < D := by
    exact_mod_cast (show 0 < D by omega)
  have h := rankin_clear_denominators (Fintype.card ι) D w hM hDpos (Nat.cast_nonneg w)
    (hlower.trans hupper)
  rw [hcard] at h
  push_cast at h
  exact three_mul_w_le_two_mul_d_of_rankin_inequality d w D hD hd h

end Erdos1084

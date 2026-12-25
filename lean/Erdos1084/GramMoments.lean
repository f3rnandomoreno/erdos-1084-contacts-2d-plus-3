module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Erdos1084.Rankin

@[expose] public section

/-! Gram moments of finite families in real inner-product spaces, for Lemma `w`. -/
namespace Erdos1084

open scoped BigOperators
open Module (finrank)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum of all Gram entries is the squared norm of the sum of the vectors. -/
theorem gram_first_moment_nonneg (v : ι → E) :
    0 ≤ ∑ i, ∑ j, inner ℝ (v i) (v j) := by
  calc
    0 ≤ ‖∑ i, v i‖ ^ 2 := sq_nonneg _
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum]

variable [FiniteDimensional ℝ E]

/-- In positive dimension, the squared Gram entries of unit vectors sum to at least
the square of the family size divided by the dimension. -/
theorem gram_second_moment_lower_bound (v : ι → E) (hD : 1 ≤ finrank ℝ E)
    (hunit : ∀ i, ‖v i‖ = 1) :
    (Fintype.card ι : ℝ) ^ 2 / (finrank ℝ E : ℝ) ≤
      ∑ i, ∑ j, inner ℝ (v i) (v j) ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  let c (i : ι) (k : Fin (finrank ℝ E)) : ℝ := inner ℝ (b k) (v i)
  let A (k l : Fin (finrank ℝ E)) : ℝ := ∑ i, c i k * c i l
  have hinner (i j : ι) : inner ℝ (v i) (v j) = ∑ k, c i k * c j k := by
    rw [← b.sum_inner_mul_inner (v i) (v j)]
    apply Finset.sum_congr rfl
    intro k _
    change inner ℝ (v i) (b k) * c j k = inner ℝ (b k) (v i) * c j k
    rw [real_inner_comm (b k) (v i)]
  have htrace : (∑ k, A k k) = (Fintype.card ι : ℝ) := by
    calc
      (∑ k, A k k) = ∑ i, ∑ k, c i k * c i k := Finset.sum_comm
      _ = ∑ i, inner ℝ (v i) (v i) := Finset.sum_congr rfl fun i _ => (hinner i i).symm
      _ = _ := by simp [hunit]
  -- Expanding the squares and exchanging the two pair indices gives the
  -- sum of squares of the coordinate products accumulated in `A`.
  have hmoment : (∑ i, ∑ j, inner ℝ (v i) (v j) ^ 2) = ∑ k, ∑ l, A k l ^ 2 := by
    calc
      _ = ∑ p : ι × ι, ∑ q : Fin (finrank ℝ E) × Fin (finrank ℝ E),
          (c p.1 q.1 * c p.1 q.2) * (c p.2 q.1 * c p.2 q.2) := by
        simp only [Fintype.sum_prod_type, hinner, pow_two, Fintype.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_mul_mul_comm _ _ _ _
      _ = ∑ q : Fin (finrank ℝ E) × Fin (finrank ℝ E), ∑ p : ι × ι,
          (c p.1 q.1 * c p.1 q.2) * (c p.2 q.1 * c p.2 q.2) := Finset.sum_comm
      _ = _ := by simp only [A, pow_two, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  have hDpos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr hD
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin (finrank ℝ E) => (1 : ℝ)) (fun k => A k k)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fin, htrace] at hcauchy
  calc
    _ ≤ ∑ k, A k k ^ 2 := (div_le_iff₀ hDpos).mpr (by simpa only [mul_comm] using hcauchy)
    _ ≤ ∑ k, ∑ l, A k l ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      exact Finset.single_le_sum (fun l _ => sq_nonneg (A k l)) (Finset.mem_univ k)
    _ = _ := hmoment.symm

/-- The Rankin conclusion for a normalized family of vectors with the cardinality,
dimension, and off-diagonal upper bound from Lemma `w`. -/
theorem three_mul_w_le_two_mul_d_of_unit_vectors (v : ι → E) (d w D : ℕ)
    (hdim : finrank ℝ E = D) (hD : 1 ≤ D) (hd : D + w = d + 1)
    (hcard : Fintype.card ι = 2 * D + w + 1) (hunit : ∀ i, ‖v i‖ = 1)
    (hoff : ∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ 1 / ((w : ℝ) + 1)) :
    3 * w ≤ 2 * d := by
  subst D
  exact three_mul_w_le_two_mul_d_of_gram_moments (fun i j => inner ℝ (v i) (v j))
    d w (finrank ℝ E) hD hd hcard
    (fun i => inner_self_eq_one_of_norm_eq_one (hunit i))
    (fun i j hij => ⟨neg_one_le_real_inner_of_norm_eq_one (hunit i) (hunit j), hoff i j hij⟩)
    (gram_first_moment_nonneg v) (gram_second_moment_lower_bound v hD hunit)

end Erdos1084

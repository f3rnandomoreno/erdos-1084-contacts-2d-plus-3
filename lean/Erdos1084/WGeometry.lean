module

public import Erdos1084.GramMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! The radius and normalization estimates in Lemma `w` of the manuscript. -/
namespace Erdos1084

open scoped BigOperators
open Module (finrank)

variable {ι κ E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The sum of squared distances over ordered pairs, in terms of the squared norms
and the squared norm of the vector sum. -/
theorem sum_pairwise_norm_sub_sq (v : ι → E) :
    (∑ i, ∑ j, ‖v i - v j‖ ^ 2) =
      2 * (Fintype.card ι : ℝ) * (∑ i, ‖v i‖ ^ 2) - 2 * ‖∑ i, v i‖ ^ 2 := by
  simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  ring

/-- A nonempty family of points with unit separation on a sphere of radius `r`
satisfies `(w - 1) / (2 * w) ≤ r²`, where `w` is the family size. -/
theorem sq_radius_lower_bound_of_unit_separated (W : ι → E) (o : E) (r : ℝ)
    (hw : 1 ≤ Fintype.card ι) (hW : ∀ i, ‖W i - o‖ = r)
    (hsep : ∀ i j, i ≠ j → 1 ≤ ‖W i - W j‖) :
    ((Fintype.card ι : ℝ) - 1) / (2 * (Fintype.card ι : ℝ)) ≤ r ^ 2 := by
  classical
  let w : ℝ := Fintype.card ι
  have hwpos : 0 < w := Nat.cast_pos.mpr hw
  have hrow (i : ι) : w - 1 ≤ ∑ j, ‖W i - W j‖ ^ 2 := by
    calc
      w - 1 = ∑ j : ι, ((1 : ℝ) - if j = i then 1 else 0) := by
        simp [w, Finset.sum_sub_distrib, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hij : i = j
        · subst j
          simp
        · have hji : j ≠ i := Ne.symm hij
          simpa [hji] using pow_le_pow_left₀ zero_le_one (hsep i j hij) 2
  have hlower : w * (w - 1) ≤ ∑ i, ∑ j, ‖W i - W j‖ ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrow i)
  have hsub (i j : ι) : (W i - o) - (W j - o) = W i - W j := by abel
  have hvariance := sum_pairwise_norm_sub_sq (fun i => W i - o)
  simp only [hsub, hW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hvariance
  change (w - 1) / (2 * w) ≤ r ^ 2
  apply (div_le_iff₀ (mul_pos two_pos hwpos)).2
  apply (mul_le_mul_iff_left₀ hwpos).1
  nlinarith only [hlower, hvariance, sq_nonneg (‖∑ i, (W i - o)‖)]

/-- Normalize a unit-separated family of vectors on a common sphere. The upper
bound on the squared radius gives the off-diagonal inner-product bound. -/
theorem normalize_unit_separated_sphere (u : κ → F) (w : ℕ) (ρ : ℝ)
    (hρ : 0 < ρ) (hs : ∀ i, ‖u i‖ = ρ) (hsep : ∀ i j, i ≠ j → 1 ≤ ‖u i - u j‖)
    (hcap : 2 * (w : ℝ) * ρ ^ 2 ≤ (w : ℝ) + 1) :
    (∀ i, ‖ρ⁻¹ • u i‖ = 1) ∧
      ∀ i j, i ≠ j → inner ℝ (ρ⁻¹ • u i) (ρ⁻¹ • u j) ≤ 1 / ((w : ℝ) + 1) := by
  let v : κ → F := fun i => ρ⁻¹ • u i
  have hscale (i : κ) : ρ • v i = u i := by
    simp [v, smul_smul, hρ.ne']
  have hunit (i : κ) : ‖v i‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), hs i,
      inv_mul_cancel₀ hρ.ne']
  refine ⟨hunit, fun i j hij => ?_⟩
  change inner ℝ (v i) (v j) ≤ _
  have hdist : ‖u i - u j‖ ^ 2 = 2 * ρ ^ 2 * (1 - inner ℝ (v i) (v j)) := by
    rw [norm_sub_sq_real, hs i, hs j, ← hscale i, ← hscale j,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hsepSq : (1 : ℝ) ≤ ‖u i - u j‖ ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (hsep i j hij) 2
  have hw1 : 0 < (w : ℝ) + 1 := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hsepSq hw1.le
  rw [hdist, one_mul] at hscaled
  apply (le_div_iff₀ hw1).2
  apply (mul_le_mul_iff_left₀ (show 0 < 2 * ρ ^ 2 by positivity)).1
  nlinarith only [hcap, hscaled]

/-- For the two families in Lemma `w`, the radius estimate for `W` controls the
normalized inner products of the centered vectors of the second family. -/
theorem lemma_w_normalized_vectors (W : ι → E) (o : E) (r : ℝ)
    (hw : 1 ≤ Fintype.card ι) (hW : ∀ i, ‖W i - o‖ = r)
    (hWsep : ∀ i j, i ≠ j → 1 ≤ ‖W i - W j‖)
    (u : κ → F) (ρ : ℝ) (hρ : 0 < ρ) (hradii : ρ ^ 2 = 1 - r ^ 2)
    (hu : ∀ i, ‖u i‖ = ρ) (husep : ∀ i j, i ≠ j → 1 ≤ ‖u i - u j‖) :
    (∀ i, ‖ρ⁻¹ • u i‖ = 1) ∧
      ∀ i j, i ≠ j →
        inner ℝ (ρ⁻¹ • u i) (ρ⁻¹ • u j) ≤ 1 / ((Fintype.card ι : ℝ) + 1) := by
  apply normalize_unit_separated_sphere u (Fintype.card ι) ρ hρ hu husep
  have hwpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hw
  have hlower := (div_le_iff₀ (mul_pos two_pos hwpos)).1
    (sq_radius_lower_bound_of_unit_separated W o r hw hW hWsep)
  rw [hradii]
  linarith only [hlower]

/-- The Gram-moment conclusion when the center, radii, and the containing subspace
of the centered second family are supplied explicitly. -/
theorem three_mul_w_le_two_mul_d_of_sphere_families [Fintype κ]
    (W : ι → E) (S : κ → E) (o : E) (r ρ : ℝ) (U : Submodule ℝ E)
    [FiniteDimensional ℝ U] (d D : ℕ)
    (hw : 1 ≤ Fintype.card ι) (hW : ∀ i, ‖W i - o‖ = r)
    (hWsep : ∀ i j, i ≠ j → 1 ≤ ‖W i - W j‖)
    (hρ : 0 < ρ) (hradii : ρ ^ 2 = 1 - r ^ 2)
    (hS : ∀ i, ‖S i - o‖ = ρ) (hSsep : ∀ i j, i ≠ j → 1 ≤ ‖S i - S j‖)
    (hmem : ∀ i, S i - o ∈ U) (hdim : finrank ℝ U = D) (hD : 1 ≤ D)
    (hd : D + Fintype.card ι = d + 1) (hcard : Fintype.card κ = 2 * D + Fintype.card ι + 1) :
    3 * Fintype.card ι ≤ 2 * d := by
  let u (i : κ) : U := ⟨S i - o, hmem i⟩
  have husep (i j : κ) (hij : i ≠ j) : 1 ≤ ‖u i - u j‖ := by
    change 1 ≤ ‖(S i - o) - (S j - o)‖
    have hsub : (S i - o) - (S j - o) = S i - S j := by abel
    rw [hsub]
    exact hSsep i j hij
  obtain ⟨hunit, hoff⟩ :=
    lemma_w_normalized_vectors W o r hw hW hWsep u ρ hρ hradii hS husep
  exact three_mul_w_le_two_mul_d_of_unit_vectors (fun i => ρ⁻¹ • u i)
    d (Fintype.card ι) D hdim hD hd hcard hunit hoff

end Erdos1084

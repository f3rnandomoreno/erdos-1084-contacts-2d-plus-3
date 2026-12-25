module

public import Erdos1084.Spectral
public import Erdos1084.Center

@[expose] public section

/-! The affine dependence space of Lemma 2 in the manuscript: exactly the
sum-zero null directions of the squared-distance quadratic form. -/
namespace Erdos1084

open scoped Finset
open Module (finrank)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def affineRelationMap (v : ι → E) : (ι → ℝ) →ₗ[ℝ] ℝ × E :=
  Fintype.linearCombination ℝ fun p : ι => ((1 : ℝ), v p)

lemma affineRelationMap_apply (v : ι → E) (x : ι → ℝ) :
    affineRelationMap v x = (∑ p, x p, ∑ p, x p • v p) := by
  rw [affineRelationMap, Fintype.linearCombination_apply]
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

lemma mem_affineRelation_iff (v : ι → E) (x : ι → ℝ) :
    x ∈ LinearMap.ker (affineRelationMap v) ↔ (∑ p, x p = 0) ∧ distanceBilinear v x x = 0 := by
  rw [LinearMap.mem_ker, affineRelationMap_apply]
  constructor
  · intro h
    have hs : ∑ p, x p = 0 := by simpa using congrArg Prod.fst h
    have hw : ∑ p, x p • v p = 0 := by simpa using congrArg Prod.snd h
    refine ⟨hs, ?_⟩
    rw [distanceBilinear_self, distanceKernel_quadratic v x hs, hw]
    simp
  · rintro ⟨hs, hq⟩
    rw [distanceBilinear_self, distanceKernel_quadratic v x hs] at hq
    have hn : ‖∑ p, x p • v p‖ = 0 := by nlinarith [norm_nonneg (∑ p, x p • v p)]
    have hw := norm_eq_zero.mp hn
    simp [hs, hw]

/-- In Lemma 2(c), multiplying an affine relation by I − N gives a constant vector. -/
theorem distanceKernel_mulVec_of_affineRelation (v : ι → E) (x : ι → ℝ)
    (hx : x ∈ LinearMap.ker (affineRelationMap v)) :
    (distanceKernel v).mulVec x = fun _ => -(∑ q, x q * ‖v q‖ ^ 2) := by
  have hs := ((mem_affineRelation_iff v x).mp hx).1
  have hw : (∑ q, x q • v q) = 0 := by
    rw [LinearMap.mem_ker, affineRelationMap_apply] at hx
    simpa using congrArg Prod.snd hx
  funext p
  change (∑ q, distanceKernel v p q * x q) = -(∑ q, x q * ‖v q‖ ^ 2)
  rw [distanceKernel_row v x hs p, hw]
  simp

/-- The null directions have dimension at least n−1−d, in additive form. -/
theorem affineRelation_dimension [FiniteDimensional ℝ E] (v : ι → E) :
    Fintype.card ι ≤ finrank ℝ (LinearMap.ker (affineRelationMap v)) + finrank ℝ E + 1 := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (affineRelationMap v)
  have h₂ := Submodule.finrank_le (LinearMap.range (affineRelationMap v))
  simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h₁ h₂
  omega

end Erdos1084

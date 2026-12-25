module

public import Erdos1084.WGeometry
public import Mathlib.Geometry.Euclidean.Circumcenter

@[expose] public section

/-! Circumcenter and orthogonal complement for the two families in Lemma `w`. -/
namespace Erdos1084

open scoped InnerProductSpace
open Module (finrank)

variable {ι κ E : Type*} [Fintype ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two families at unit cross-distance have a common center in the affine span
of the affinely independent first family. The second family lies on a sphere
in the translated orthogonal complement, with positive radius and dimension
as soon as it contains two distinct points. -/
theorem unit_cross_distances_center (W : ι → E) (S : κ → E)
    (hW : AffineIndependent ℝ W) (hS : ∃ a b, S a ≠ S b)
    (hcross : ∀ i j, ‖W i - S j‖ = 1) :
    ∃ (o : E) (r ρ : ℝ),
      o ∈ affineSpan ℝ (Set.range W) ∧ (∀ i, ‖W i - o‖ = r) ∧
      (∀ j, S j - o ∈ (affineSpan ℝ (Set.range W)).directionᗮ) ∧
      (∀ j, ‖S j - o‖ = ρ) ∧ 0 < ρ ∧ ρ ^ 2 = 1 - r ^ 2 ∧
      1 ≤ finrank ℝ (affineSpan ℝ (Set.range W)).directionᗮ := by
  classical
  let n := Fintype.card ι - 1
  have hcard : Fintype.card ι = n + 1 := by
    have := Fintype.card_pos (α := ι)
    dsimp [n]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let T : Affine.Simplex ℝ E n := ⟨W ∘ e, hW.comp_embedding e.toEmbedding⟩
  have hrange : Set.range T.points = Set.range W := by
    change Set.range (W ∘ e) = Set.range W
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  have hdist (j : κ) (i : Fin (n + 1)) : dist (T.points i) (S j) = 1 := by
    exact (dist_eq_norm _ _).trans (hcross (e i) j)
  have hproj (j : κ) : (T.orthogonalProjectionSpan (S j) : E) = T.circumcenter :=
    T.orthogonalProjection_eq_circumcenter_of_dist_eq (hdist j)
  have hmem (j : κ) : S j - T.circumcenter ∈ (affineSpan ℝ (Set.range W)).directionᗮ := by
    rw [← hrange, ← hproj j]
    exact EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal
      (affineSpan ℝ (Set.range T.points)) (S j)
  have hsq (j : κ) : ‖S j - T.circumcenter‖ ^ 2 = 1 - T.circumradius ^ 2 := by
    simpa only [dist_eq_norm, pow_two, one_mul] using
      T.dist_circumcenter_sq_eq_sq_sub_circumradius (hdist j) (hproj j)
  obtain ⟨a, b, hab⟩ := hS
  have hnorm (j : κ) : ‖S j - T.circumcenter‖ = ‖S a - T.circumcenter‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hsq j).trans (hsq a).symm)
  have hρ : 0 < ‖S a - T.circumcenter‖ := by
    by_contra! h
    have ha := le_antisymm h (norm_nonneg _)
    have hb := (hnorm b).trans ha
    exact hab ((sub_eq_zero.mp (norm_eq_zero.mp ha)).trans
      (sub_eq_zero.mp (norm_eq_zero.mp hb)).symm)
  refine ⟨T.circumcenter, T.circumradius, ‖S a - T.circumcenter‖, ?_, ?_,
    hmem, hnorm, hρ, hsq a, ?_⟩
  · rw [← hrange]
    exact T.circumcenter_mem_affineSpan
  · intro i
    simpa only [dist_eq_norm, T, Function.comp_apply, Equiv.apply_symm_apply] using
      T.dist_circumcenter_eq_circumradius (e.symm i)
  · apply Nat.succ_le_of_lt
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨S a - T.circumcenter, hmem a⟩, ?_⟩
    intro h
    have hzero : S a - T.circumcenter = 0 := congrArg Subtype.val h
    simp [hzero] at hρ

/-- The direction has dimension `w - 1`, so its orthogonal complement has
dimension `d + 1 - w`. The second identity gives this dimension in additive form. -/
theorem lemma_w_affineSpan_dimensions (W : ι → E) (hW : AffineIndependent ℝ W) :
    finrank ℝ (affineSpan ℝ (Set.range W)).direction = Fintype.card ι - 1 ∧
      finrank ℝ (affineSpan ℝ (Set.range W)).directionᗮ + Fintype.card ι = finrank ℝ E + 1 := by
  have hspan : finrank ℝ (affineSpan ℝ (Set.range W)).direction + 1 = Fintype.card ι := by
    rw [direction_affineSpan]
    exact hW.finrank_vectorSpan_add_one
  have horth := (affineSpan ℝ (Set.range W)).direction.finrank_add_finrank_orthogonal
  exact ⟨by omega, by omega⟩

/-- The bound of Lemma `w` for supplied families with unit cross-distances,
affine independence of `W`, and total cardinality `2d + 3`. -/
theorem three_mul_w_le_two_mul_d_of_unit_cross_distances [Fintype κ]
    (W : ι → E) (S : κ → E) (hW : AffineIndependent ℝ W) (hS : ∃ a b, S a ≠ S b)
    (hcross : ∀ i j, ‖W i - S j‖ = 1)
    (hWsep : ∀ i j, i ≠ j → 1 ≤ ‖W i - W j‖)
    (hSsep : ∀ i j, i ≠ j → 1 ≤ ‖S i - S j‖)
    (hcard : Fintype.card ι + Fintype.card κ = 2 * finrank ℝ E + 3) :
    3 * Fintype.card ι ≤ 2 * finrank ℝ E := by
  obtain ⟨o, r, ρ, _, hWr, hmem, hSr, hρ, hradii, hD⟩ :=
    unit_cross_distances_center W S hW hS hcross
  let U := (affineSpan ℝ (Set.range W)).directionᗮ
  have hd : finrank ℝ U + Fintype.card ι = finrank ℝ E + 1 :=
    (lemma_w_affineSpan_dimensions W hW).2
  exact three_mul_w_le_two_mul_d_of_sphere_families W S o r ρ U
    (finrank ℝ E) (finrank ℝ U) Fintype.card_pos hWr hWsep hρ hradii hSr hSsep
    hmem rfl hD hd (by omega)

end Erdos1084

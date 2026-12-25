module

public import Erdos1084.Center
public import Erdos1084.ComponentDimensions

@[expose] public section

/-! The sphere and noncontact geometry of the counting lemma. -/
namespace Erdos1084

open scoped Finset

variable {ι α E : Type*} [Fintype ι] [Fintype α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalize a positive eigenvector at eigenvalue one for use in the center identity. -/
theorem normalized_critical_weights [Nonempty ι] (v : ι → E) (x : ι → ℝ)
    (hx : ∀ p, 0 < x p) (he : RowEigen (noncontactMatrix v) x 1) :
    ∃ y : ι → ℝ, (∑ q, y q = 1) ∧ (∀ q, 0 < y q) ∧
      ∀ p, ∑ q, distanceKernel v p q * y q = 0 := by
  let total : ℝ := ∑ q, x q
  have htotal : 0 < total := Finset.sum_pos (fun p _ => hx p) Finset.univ_nonempty
  refine ⟨fun q => x q * total⁻¹, ?_, fun q => mul_pos (hx q) (inv_pos.mpr htotal), ?_⟩
  · rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ htotal.ne'
  · intro p
    have hrow : (∑ q, distanceKernel v p q * x q) = 0 := by
      simpa only [sub_self, zero_mul] using distanceKernel_eigen_of_noncontact v x 1 he p
    simp only [← mul_assoc, ← Finset.sum_mul, hrow, zero_mul]

/-- On the sphere of squared radius one half, the Gram matrix has entries
`distanceKernel v p q / 2`. The quadratic form of the kernel is nonnegative
on all coefficient vectors. -/
theorem sphere_distanceKernel_gram (v : ι → E) (c : E)
    (hsphere : ∀ p, ‖v p - c‖ ^ 2 = 1 / 2) :
    (∀ p q, distanceKernel v p q = 2 * inner ℝ (v p - c) (v q - c)) ∧
      ∀ x : ι → ℝ, distanceBilinear v x x = 2 * ‖∑ q, x q • (v q - c)‖ ^ 2 := by
  have hentry (p q : ι) : distanceKernel v p q = 2 * inner ℝ (v p - c) (v q - c) := by
    have hsub : (v p - c) - (v q - c) = v p - v q := by abel
    rw [distanceKernel, ← hsub, norm_sub_sq_real, hsphere p, hsphere q]
    ring
  refine ⟨hentry, fun x => ?_⟩
  let w : E := ∑ q, x q • (v q - c)
  have hrow (p : ι) :
      (∑ q, distanceKernel v p q * x q) = 2 * inner ℝ (v p - c) w := by
    calc
      _ = ∑ q, 2 * inner ℝ (v p - c) (x q • (v q - c)) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [hentry p q, real_inner_smul_right]
        ring
      _ = _ := by rw [← Finset.mul_sum, ← inner_sum]
  rw [distanceBilinear_self]
  calc
    _ = ∑ p, 2 * inner ℝ (x p • (v p - c)) w := by
      apply Finset.sum_congr rfl
      intro p _
      rw [hrow p, real_inner_smul_left]
      ring
    _ = 2 * inner ℝ w w := by rw [← Finset.mul_sum, ← sum_inner]
    _ = _ := by rw [real_inner_self_eq_norm_sq]

/-- Counting (i): every point outside the component containing the critical block
lies on its critical sphere. -/
theorem outside_component_on_critical_sphere (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent) (u : ι → α)
    (hu : ∀ p, (noncontactGraph v).connectedComponentMk (u p) = S)
    (y : ι → ℝ) (hy : ∑ q, y q = 1)
    (hrow : ∀ p, ∑ q, distanceKernel (v ∘ u) p q * y q = 0)
    (z : α) (hz : (noncontactGraph v).connectedComponentMk z ≠ S) :
    ‖v z - weightedCenter (v ∘ u) y‖ ^ 2 = 1 / 2 := by
  have hcross := (noncontactGraph_component_blocks v hsep).1
  have hcontact (q : ι) : ‖v z - (v ∘ u) q‖ = 1 :=
    hcross ((noncontactGraph v).connectedComponentMk z) S hz ⟨z, rfl⟩ ⟨u q, hu q⟩
  have hvariance := (critical_center (v ∘ u) y hy hrow).1
  have hdist := weighted_distance (v ∘ u) y hy (v z)
  simp only [hcontact, one_pow, mul_one, hy, hvariance] at hdist
  linarith only [hdist]

/-- Counting (ii): the noncontact graph of a configuration on the sphere has
no supercritical component. -/
theorem sphere_component_maxEigenvalue_le_one (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (c : E)
    (hsphere : ∀ p, ‖v p - c‖ ^ 2 = 1 / 2) (K : (noncontactGraph v).ConnectedComponent) :
    (noncontactComponentMaxEigenvalue v hsep K).val ≤ 1 := by
  letI : Fintype K := Fintype.ofFinite K
  let points (p : K) := v p
  let lam := (noncontactComponentMaxEigenvalue v hsep K).val
  obtain ⟨y, hy, he, _⟩ := (noncontactComponentMaxEigenvalue v hsep K).property
  obtain ⟨p⟩ := K.connected_toSimpleGraph.nonempty
  have hpos := sum_sq_pos_of_exists_ne_zero y ⟨p, (hy p).ne'⟩
  have hquad := distanceBilinear_eigen points y (1 - lam)
    (distanceKernel_eigen_of_noncontact points y lam he)
  have hnonneg : 0 ≤ distanceBilinear points y y := by
    rw [(sphere_distanceKernel_gram points c (fun p => hsphere p)).2 y]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  rw [hquad] at hnonneg
  change lam ≤ 1
  exact le_of_not_gt fun hsuper =>
    (not_lt_of_ge hnonneg) (mul_neg_of_neg_of_pos (sub_neg.mpr hsuper) hpos)

/-- Counting (iii): a critical component on the sphere has its center at the
center of that sphere, and every point off the sphere has a noncontact in it. -/
theorem critical_sphere_component_center_and_adj (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (c : E) :
    let Z := {p : α // ‖v p - c‖ ^ 2 = 1 / 2}
    letI : Fintype Z := Fintype.ofFinite Z
    let points : Z → E := fun p => v p.1
    let hsepZ : ∀ p q, p ≠ q → 1 ≤ ‖points p - points q‖ :=
      fun p q hpq => hsep p.1 q.1 (fun h => hpq (Subtype.ext h))
    ∀ K : (noncontactGraph points).ConnectedComponent,
      (noncontactComponentMaxEigenvalue points hsepZ K).val = 1 →
      letI : Fintype K := Fintype.ofFinite K
      ∃ y : K → ℝ, (∑ q, y q = 1) ∧ (∀ q, 0 < y q) ∧
        (∀ p, ∑ q, distanceKernel (fun r : K => points r) p q * y q = 0) ∧
        weightedCenter (fun p : K => points p) y = c ∧
        ∀ z : α, ‖v z - c‖ ^ 2 ≠ 1 / 2 →
          ∃ q : K, (noncontactGraph v).Adj z (q.1.1) := by
  dsimp only
  let Z := {p : α // ‖v p - c‖ ^ 2 = 1 / 2}
  letI : Fintype Z := Fintype.ofFinite Z
  let points : Z → E := fun p => v p.1
  let hsepZ : ∀ p q, p ≠ q → 1 ≤ ‖points p - points q‖ :=
    fun p q hpq => hsep p.1 q.1 (fun h => hpq (Subtype.ext h))
  intro K hK
  letI : Fintype K := Fintype.ofFinite K
  letI : Nonempty K := K.connected_toSimpleGraph.nonempty
  let block (p : K) := points p
  obtain ⟨x, hx, he, _⟩ := (noncontactComponentMaxEigenvalue points hsepZ K).property
  have hcrit : (noncontactComponentMaxEigenvalue points hsepZ K).val = 1 := hK
  rw [hcrit] at he
  obtain ⟨y, hy, hpos, hrow⟩ := normalized_critical_weights block x hx he
  have hvariance := (critical_center block y hy hrow).1
  have hradius (p : K) : ‖c - block p‖ ^ 2 = 1 / 2 := by
    rw [norm_sub_rev]
    exact p.1.property
  have hdist := weighted_distance block y hy c
  simp only [hradius, ← Finset.sum_mul, hy, one_mul, hvariance] at hdist
  have hsq : ‖c - weightedCenter block y‖ ^ 2 = 0 := by
    linarith only [hdist]
  rw [pow_two] at hsq
  have hzero : ‖c - weightedCenter block y‖ = 0 := (mul_eq_zero.mp hsq).elim id id
  have hcenter : weightedCenter block y = c := (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  refine ⟨y, hy, hpos, hrow, hcenter, ?_⟩
  intro z hz
  have hsepz (q : K) : 1 ≤ ‖v z - block q‖ := by
    apply hsep z q.1.1
    intro heq
    apply hz
    rw [heq]
    exact q.1.property
  by_contra hnone
  have hcontact (q : K) : ‖v z - block q‖ = 1 := by
    have hnot : ¬ 1 < ‖v z - block q‖ := fun h => hnone ⟨q, h⟩
    exact le_antisymm (le_of_not_gt hnot) (hsepz q)
  have hs := (critical_contact_iff block y hy hpos hrow (v z) hsepz).2 hcontact
  rw [hcenter] at hs
  exact hz hs

end Erdos1084

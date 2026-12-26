module

public import Erdos1084.Structural

@[expose] public section

/-! The geometric conclusion of Theorem 1(i) and its finite-set formulation. -/
namespace Erdos1084

open Module (finrank)
open scoped Finset

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E]

/-- On a critical two-vertex block, the two positive eigenvector equations
force the common off-diagonal entry to be one. -/
theorem critical_pair_distance (v : α → E) (hcard : Fintype.card α = 2)
    (x : α → ℝ) (hx : ∀ p, 0 < x p) (he : RowEigen (noncontactMatrix v) x 1) :
    ∃ p q, ‖v p - v q‖ = Real.sqrt 2 := by
  classical
  let e : Fin 2 ≃ α := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let p := e 0
  let q := e 1
  have hpq : p ≠ q := fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)
  let a := ‖v p - v q‖ ^ 2 - 1
  have hrow (r : α) :
      noncontactMatrix v r p * x p + noncontactMatrix v r q * x q = x r := by
    have hr := he r
    rw [← e.sum_comp (fun j => noncontactMatrix v r j * x j), Fin.sum_univ_two,
      one_mul] at hr
    exact hr
  have hp : a * x q = x p := by
    simpa [noncontactMatrix, hpq, a] using hrow p
  have hq : a * x p = x q := by
    simpa [noncontactMatrix, Ne.symm hpq, norm_sub_rev (v q) (v p), a] using hrow q
  have ha : 0 < a := pos_of_mul_pos_left (hp.symm ▸ hx p) (hx q).le
  have hasq : a ^ 2 * x p = 1 * x p := by
    rw [pow_two, mul_assoc, hq, hp, one_mul]
  have haone : a = 1 := (sq_eq_sq₀ ha.le zero_le_one).mp (by
    simpa using mul_right_cancel₀ (hx p).ne' hasq)
  refine ⟨p, q, (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_⟩
  rw [Real.sq_sqrt (by norm_num)]
  dsimp [a] at haone
  linarith

variable [InnerProductSpace ℝ E]

/-- Each critical pair on the radius-`1/√2` sphere gives an antipodal axis.
Axes from distinct components are orthogonal. -/
theorem orthonormal_of_critical_pairs_on_sphere (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (c : E)
    (hsphere : ∀ p, ‖v p - c‖ ^ 2 = 1 / 2)
    (hpair : ∀ K : (noncontactGraph v).ConnectedComponent,
      letI : Fintype K := Fintype.ofFinite _
      (noncontactComponentMaxEigenvalue v hsep K).val = 1 ∧ Fintype.card K = 2) :
    ∃ u : (noncontactGraph v).ConnectedComponent → E, Orthonormal ℝ u ∧
      ∀ K, c + (1 / Real.sqrt 2 : ℝ) • u K ∈ Set.range v ∧
        c - (1 / Real.sqrt 2 : ℝ) • u K ∈ Set.range v := by
  classical
  let G := noncontactGraph v
  have hdiam (K : G.ConnectedComponent) : ∃ p q : K, ‖v p - v q‖ = Real.sqrt 2 := by
    let : Fintype K := Fintype.ofFinite _
    obtain ⟨x, hx, he, _⟩ := (noncontactComponentMaxEigenvalue v hsep K).property
    rw [(hpair K).1] at he
    exact critical_pair_distance (fun p : K => v p) (hpair K).2 x hx he
  choose p q hpq using hdiam
  have hsqrt : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hgram := (sphere_distanceKernel_gram v c hsphere).1
  have hantipodal (K : G.ConnectedComponent) : v (p K) - c = -(v (q K) - c) := by
    have hinner := hgram (p K) (q K)
    rw [distanceKernel, hpq K, hsqrt] at hinner
    have hz : ‖(v (p K) - c) + (v (q K) - c)‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hsphere _, hsphere _]
      linarith
    have hnorm : ‖(v (p K) - c) + (v (q K) - c)‖ = 0 := by
      nlinarith
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hnorm)
  let u (K : G.ConnectedComponent) := Real.sqrt 2 • (v (p K) - c)
  refine ⟨u, orthonormal_iff_ite.mpr ?_, fun K => ?_⟩
  · intro K L
    change inner ℝ (Real.sqrt 2 • (v (p K) - c)) (Real.sqrt 2 • (v (p L) - c)) =
      if K = L then 1 else 0
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two, hsqrt]
    by_cases h : K = L
    · subst L
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hsphere _]
      norm_num
    · have hdist := (noncontactGraph_component_blocks v hsep).1 K L h (p K) (p L)
      have hinner := hgram (p K) (p L)
      rw [distanceKernel, hdist] at hinner
      rw [ite_eq_right h]
      linarith
  · have hscale : (1 / Real.sqrt 2 : ℝ) • u K = v (p K) - c := by
      dsimp [u]
      rw [smul_smul, div_mul_cancel₀ _ (Real.sqrt_pos.2 (by norm_num)).ne', one_smul]
    refine ⟨⟨p K, ?_⟩, ⟨q K, ?_⟩⟩
    · rw [hscale]
      abel
    · rw [hscale, hantipodal K, sub_neg_eq_add]
      abel

/-- Theorem 1(i) for a finite indexing of points in a real inner-product space. -/
theorem noncontact_exists_cross_polytope [FiniteDimensional ℝ E] (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hd : 10 ≤ finrank ℝ E) (hsize : Fintype.card α = 2 * finrank ℝ E + 3)
    (hedges : (noncontactGraph v).edgeSet.ncard ≤ 4 * finrank ℝ E + 2) :
    ∃ (c : E) (u : Fin (finrank ℝ E) → E), Orthonormal ℝ u ∧
      ∀ i, c + (1 / Real.sqrt 2 : ℝ) • u i ∈ Set.range v ∧
        c - (1 / Real.sqrt 2 : ℝ) • u i ∈ Set.range v := by
  classical
  obtain ⟨_, _, _, c, _, _, hcard, hpair⟩ :=
    noncontact_exists_sphere_with_critical_pairs v hsep hd hsize hedges
  let Z := {p : α // ‖v p - c‖ ^ 2 = 1 / 2}
  let : Fintype Z := Fintype.ofFinite _
  let z : Z → E := fun p => v p.val
  let hsepZ : ∀ p q, p ≠ q → 1 ≤ ‖z p - z q‖ :=
    fun p q hpq => hsep p.val q.val (fun h => hpq (Subtype.ext h))
  let K := (noncontactGraph z).ConnectedComponent
  let : Fintype K := Fintype.ofFinite _
  let e : Fin (finrank ℝ E) ≃ K := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    exact hcard.symm)
  obtain ⟨u, hu, hmem⟩ :=
    orthonormal_of_critical_pairs_on_sphere z hsepZ c (fun p => p.property) hpair
  have hrange : Set.range z ⊆ Set.range v := by
    rintro _ ⟨p, rfl⟩
    exact ⟨p.val, rfl⟩
  exact ⟨c, u ∘ e, hu.comp e e.injective, fun i =>
    ⟨hrange (hmem (e i)).1, hrange (hmem (e i)).2⟩⟩

/-- Graph edges on the point subtype count exactly the unordered noncontacts
used in the finite-set statement. -/
theorem noncontactGraph_edgeSet_ncard_finset {d : ℕ} (s : Finset (Point d)) :
    (noncontactGraph (fun p : s => (p : Point d))).edgeSet.ncard = noncontactNum s := by
  classical
  let G := noncontactGraph (fun p : s => (p : Point d))
  let mapPoints : Sym2 s → Sym2 (Point d) := Sym2.map Subtype.val
  have hinj : Function.Injective mapPoints := Sym2.map.injective Subtype.val_injective
  have hdist (x y : Point d) : dist s(x, y).out.1 s(x, y).out.2 = dist x y := by
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(x, y)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, dist_comm]
  have himage : mapPoints '' G.edgeSet =
      ↑(s.sym2.filter fun p => 1 < dist p.out.1 p.out.2) := by
    ext a
    refine Sym2.inductionOn a ?_
    intro x y
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mk_mem_sym2_iff, hdist]
    constructor
    · rintro ⟨b, hb, hxy⟩
      induction b using Sym2.ind with
      | h p q =>
        change s((p : Point d), (q : Point d)) = s(x, y) at hxy
        have hadj := (G.mem_edgeSet.mp hb)
        change 1 < ‖(p : Point d) - (q : Point d)‖ at hadj
        rw [← dist_eq_norm] at hadj
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨p.property, q.property⟩, hadj⟩
        · exact ⟨⟨q.property, p.property⟩, by simpa only [dist_comm] using hadj⟩
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      refine ⟨s((⟨x, hx⟩ : s), (⟨y, hy⟩ : s)), G.mem_edgeSet.mpr ?_, rfl⟩
      change 1 < ‖x - y‖
      rwa [← dist_eq_norm]
  change G.edgeSet.ncard = _
  rw [← Set.ncard_image_of_injective G.edgeSet hinj, himage, Set.ncard_coe_finset]
  rfl

/-- Theorem 1(i) in the exact finite-set formulation of `Statements.lean`. -/
theorem theorem1_i : structuralGoal := by
  classical
  intro d s hd hsize hsep hnoncontact
  let v : s → Point d := Subtype.val
  have hdim : finrank ℝ (Point d) = d := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖ := by
    intro p q hpq
    rw [← dist_eq_norm]
    exact hsep p p.property q q.property (fun h => hpq (Subtype.ext h))
  have hcard : Fintype.card s = 2 * finrank ℝ (Point d) + 3 := by
    rw [hdim, Fintype.card_coe, hsize]
  have hedges : (noncontactGraph v).edgeSet.ncard ≤ 4 * finrank ℝ (Point d) + 2 := by
    rw [hdim, noncontactGraph_edgeSet_ncard_finset]
    exact hnoncontact
  obtain ⟨c, u, hu, hmem⟩ :=
    noncontact_exists_cross_polytope v hv (hdim.symm ▸ hd) hcard hedges
  let e : Fin d ≃ Fin (finrank ℝ (Point d)) := finCongr hdim.symm
  have hmem' : Set.range v ⊆ (s : Set (Point d)) := by
    rintro _ ⟨p, rfl⟩
    exact p.property
  exact ⟨c, u ∘ e, hu.comp e e.injective, fun i =>
    ⟨hmem' (hmem (e i)).1, hmem' (hmem (e i)).2⟩⟩

end Erdos1084

module

public import Erdos1084.CountingGeometry

@[expose] public section

/-! Spectral restriction and the component counts in the counting lemma. -/
namespace Erdos1084

open scoped Finset
open Module (finrank)

variable {α β E : Type*} [Fintype α] [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem matrixQuadratic_eq_of_rowEigen (M : Matrix α α ℝ)
    (x : α → ℝ) (lam : ℝ) (he : RowEigen M x lam) :
    matrixQuadratic M x = lam * (∑ p, x p ^ 2) := by
  unfold matrixQuadratic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = x p * (∑ q, M p q * x q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = _ := by rw [he p]; ring

private noncomputable def extendCoefficients (e : β ↪ α) (x : β → ℝ) (p : α) : ℝ := by
  classical
  exact if h : ∃ q, e q = p then x (Classical.choose h) else 0

private theorem sum_extendCoefficients (e : β ↪ α) (x : β → ℝ)
    (f : α → ℝ → ℝ) (hf : ∀ p, f p 0 = 0) :
    (∑ p, f p (extendCoefficients e x p)) = ∑ q, f (e q) (x q) := by
  classical
  calc
    _ = ∑ p ∈ Finset.univ.map e, f p (extendCoefficients e x p) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      have hn : ¬ ∃ q, e q = p := by
        rintro ⟨q, rfl⟩
        exact hp (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩)
      simp [extendCoefficients, hn, hf]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro q _
      have h : ∃ r, e r = e q := ⟨q, rfl⟩
      have hq : Classical.choose h = q := e.injective (Classical.choose_spec h)
      rw [extendCoefficients, dif_pos h, hq]

/-- A nonzero eigenvector on a restriction gives a lower bound for every global
Rayleigh bound on the larger configuration. -/
theorem noncontact_eigenvalue_le_rayleigh_of_embedding (v : α → E) (e : β ↪ α)
    (x : β → ℝ) (hx : ∃ p, x p ≠ 0) (lam tau : ℝ)
    (he : RowEigen (noncontactMatrix (v ∘ e)) x lam)
    (hbound : ∀ z : α → ℝ, matrixQuadratic (noncontactMatrix v) z ≤
      tau * (∑ p, z p ^ 2)) : lam ≤ tau := by
  classical
  let z := extendCoefficients e x
  have hnorm : (∑ p, z p ^ 2) = ∑ q, x q ^ 2 :=
    sum_extendCoefficients e x (fun _ t => t ^ 2) (fun _ => by simp)
  have hentry (p q : β) :
      noncontactMatrix v (e p) (e q) = noncontactMatrix (v ∘ e) p q := by
    by_cases hpq : p = q
    · subst q
      simp [noncontactMatrix]
    · have hne : e p ≠ e q := fun h => hpq (e.injective h)
      simp [noncontactMatrix, hpq, hne]
  have hquad : matrixQuadratic (noncontactMatrix v) z =
      matrixQuadratic (noncontactMatrix (v ∘ e)) x := by
    unfold matrixQuadratic
    calc
      _ = ∑ p, ∑ q, noncontactMatrix v (e p) q * (x p * z q) :=
        sum_extendCoefficients e x
          (fun p t => ∑ q, noncontactMatrix v p q * (t * z q)) (fun _ => by simp)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        rw [sum_extendCoefficients e x
          (fun q t => noncontactMatrix v (e p) q * (x p * t)) (fun _ => by simp)]
        simp only [hentry]
  have h := hbound z
  rw [hquad, hnorm, matrixQuadratic_eq_of_rowEigen _ _ _ he] at h
  exact le_of_not_gt fun hlt =>
    (not_lt_of_ge h) (mul_lt_mul_of_pos_right hlt (sum_sq_pos_of_exists_ne_zero x hx))

private theorem componentMk_eq_of_chain {γ : Type*} (v : α → E) (u : γ → α)
    {r : γ → γ → Prop} (hu : ∀ p q, r p q → (noncontactGraph v).Adj (u p) (u q))
    {p q : γ} (hpq : Relation.ReflTransGen r p q) :
    (noncontactGraph v).connectedComponentMk (u p) =
      (noncontactGraph v).connectedComponentMk (u q) := by
  induction hpq with
  | refl => rfl
  | tail _ hab ih =>
    exact ih.trans (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (hu _ _ hab))

/-- A component of a restriction is contained in the ambient component of any
one of its vertices. -/
theorem noncontact_restricted_component_subset (v : α → E) (u : β → α)
    (K : (noncontactGraph (v ∘ u)).ConnectedComponent) (p q : K) :
    (noncontactGraph v).connectedComponentMk (u p) =
      (noncontactGraph v).connectedComponentMk (u q) :=
  componentMk_eq_of_chain v (fun r : K => u r) (fun _ _ h => h)
    ((K.toSimpleGraph.reachable_iff_reflTransGen p q).mp
      (K.connected_toSimpleGraph.preconnected p q))

/-- Restricting to a connected subset cannot raise the maximal eigenvalue. -/
theorem noncontact_restricted_component_maxEigenvalue_le (v : α → E) (u : β ↪ α)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hsep' : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ u) p - (v ∘ u) q‖)
    (K : (noncontactGraph (v ∘ u)).ConnectedComponent) (p : K) :
    (noncontactComponentMaxEigenvalue (v ∘ u) hsep' K).val ≤
      (noncontactComponentMaxEigenvalue v hsep
        ((noncontactGraph v).connectedComponentMk (u p))).val := by
  let L := (noncontactGraph v).connectedComponentMk (u p)
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype L := Fintype.ofFinite L
  let e : K ↪ L :=
    ⟨fun q => ⟨u q, noncontact_restricted_component_subset v u K q p⟩,
      fun a b h => Subtype.ext (u.injective (congrArg Subtype.val h))⟩
  obtain ⟨x, hx, he, _⟩ := (noncontactComponentMaxEigenvalue (v ∘ u) hsep' K).property
  obtain ⟨_, _, _, hbound⟩ := (noncontactComponentMaxEigenvalue v hsep L).property
  exact noncontact_eigenvalue_le_rayleigh_of_embedding (fun q : L => v q) e
    x ⟨p, (hx p).ne'⟩ _ _ he hbound

/-- Lemma 2(a) for the chosen maximal eigenvalues in the original vertex indexing. -/
theorem noncontact_component_subcritical_of_ne_supercritical (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S K : (noncontactGraph v).ConnectedComponent) (hKS : K ≠ S)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val) :
    (noncontactComponentMaxEigenvalue v hsep K).val < 1 := by
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype K := Fintype.ofFinite K
  letI : Nonempty S := S.connected_toSimpleGraph.nonempty
  letI : Nonempty K := K.connected_toSimpleGraph.nonempty
  let pointsS (p : S) := v p
  let pointsK (p : K) := v p
  obtain ⟨hcross, hblockSep, hcon⟩ := noncontactGraph_component_blocks v hsep
  obtain ⟨y, hy, he, _⟩ := (noncontactComponentMaxEigenvalue v hsep S).property
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨tau, _, htau, _, _, hbound⟩ :=
    subcritical_of_contact_blocks pointsS pointsK (hblockSep S) (hblockSep K)
      (hcon S) (hcon K) (hcross S K (Ne.symm hKS)) _ y hsuper ⟨s, (hy s).ne'⟩ he
  obtain ⟨x, hx, hex, _⟩ := (noncontactComponentMaxEigenvalue v hsep K).property
  obtain ⟨p⟩ := ‹Nonempty K›
  have h := hbound x
  rw [matrixQuadratic_eq_of_rowEigen _ _ _ hex] at h
  refine lt_of_le_of_lt (le_of_not_gt fun hlt => ?_) htau
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hlt (sum_sq_pos_of_exists_ne_zero x
    ⟨p, (hx p).ne'⟩))

/-- Every critical component of a restriction is contained in a supercritical
ambient component, when such an ambient component exists. -/
theorem noncontact_restricted_critical_component_subset (v : α → E) (u : β ↪ α)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hsep' : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ u) p - (v ∘ u) q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val)
    (K : (noncontactGraph (v ∘ u)).ConnectedComponent)
    (hcrit : (noncontactComponentMaxEigenvalue (v ∘ u) hsep' K).val = 1) (p : K) :
    (noncontactGraph v).connectedComponentMk (u p) = S := by
  by_contra hp
  have hle := noncontact_restricted_component_maxEigenvalue_le v u hsep hsep' K p
  rw [hcrit] at hle
  exact (not_lt_of_ge hle)
    (noncontact_component_subcritical_of_ne_supercritical v hsep S _ hp hsuper)

/-- A connected critical subset forces a critical component whenever the
ambient configuration has no supercritical component. -/
theorem noncontact_exists_critical_component_of_embedding [Nonempty β]
    (v : α → E) (u : β ↪ α) (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hle : ∀ K, (noncontactComponentMaxEigenvalue v hsep K).val ≤ 1)
    (hcon : PositiveConnected (noncontactMatrix (v ∘ u)))
    (y : β → ℝ) (hy : ∀ p, 0 < y p) (he : RowEigen (noncontactMatrix (v ∘ u)) y 1) :
    ∃ K, (noncontactComponentMaxEigenvalue v hsep K).val = 1 := by
  obtain ⟨p⟩ := ‹Nonempty β›
  let K := (noncontactGraph v).connectedComponentMk (u p)
  letI : Fintype K := Fintype.ofFinite K
  have hedge (a b : β) (hab : 0 < noncontactMatrix (v ∘ u) a b) :
      (noncontactGraph v).Adj (u a) (u b) := by
    have hne : a ≠ b := by
      rintro rfl
      simpa [noncontactMatrix] using hab
    simp only [noncontactMatrix, if_neg hne, Function.comp_apply] at hab
    change 1 < ‖v (u a) - v (u b)‖
    by_contra! h
    have hs := mul_le_mul h h (norm_nonneg (v (u a) - v (u b))) zero_le_one
    nlinarith only [hab, hs]
  let e : β ↪ K :=
    ⟨fun q => ⟨u q, componentMk_eq_of_chain v u hedge (hcon q p)⟩,
      fun a b h => u.injective (congrArg Subtype.val h)⟩
  obtain ⟨_, _, _, hbound⟩ := (noncontactComponentMaxEigenvalue v hsep K).property
  have hge : 1 ≤ (noncontactComponentMaxEigenvalue v hsep K).val :=
    noncontact_eigenvalue_le_rayleigh_of_embedding (fun q : K => v q) e
      y ⟨p, (hy p).ne'⟩ _ _ he hbound
  exact ⟨K, le_antisymm (hle K) hge⟩

open Classical in
/-- Each critical component occupies at least two vertices of the restriction,
disjoint from the vertices of the restriction outside the supercritical component. -/
theorem noncontact_restricted_critical_component_packing (v : α → E) (u : β ↪ α)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hsep' : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ u) p - (v ∘ u) q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val)
    (hW : ∀ p : α, (noncontactGraph v).connectedComponentMk p ≠ S → ∃ q, u q = p) :
    letI : Fintype (noncontactGraph (v ∘ u)).ConnectedComponent := Fintype.ofFinite _
    let W := {p : α // (noncontactGraph v).connectedComponentMk p ≠ S}
    letI : Fintype W := Fintype.ofFinite W
    let a := (Finset.univ.filter fun K =>
      (noncontactComponentMaxEigenvalue (v ∘ u) hsep' K).val = 1).card
    2 * a + Fintype.card W ≤ Fintype.card β := by
  classical
  dsimp only
  let G := noncontactGraph (v ∘ u)
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let W := {p : α // (noncontactGraph v).connectedComponentMk p ≠ S}
  letI : Fintype W := Fintype.ofFinite W
  let A : Finset G.ConnectedComponent := Finset.univ.filter fun K =>
    (noncontactComponentMaxEigenvalue (v ∘ u) hsep' K).val = 1
  let block (K : A) : Type _ := ↥K.val
  letI (K : A) : Fintype (block K) := Fintype.ofFinite _
  let wpoint (p : W) := Classical.choose (hW p p.property)
  have hwpoint (p : W) : u (wpoint p) = p := Classical.choose_spec (hW p p.property)
  have hcrit (K : A) : (noncontactComponentMaxEigenvalue (v ∘ u) hsep' K.val).val = 1 :=
    (Finset.mem_filter.mp K.property).2
  have hinS (b : Sigma block) : (noncontactGraph v).connectedComponentMk (u b.2) = S :=
    noncontact_restricted_critical_component_subset v u hsep hsep' S hsuper
      b.1.val (hcrit b.1) b.2
  let pack : Sigma block ⊕ W → β := Sum.elim (fun b => b.2.val) wpoint
  have hinj : Function.Injective pack := by
    intro x z h
    cases x with
    | inl x =>
      cases z with
      | inl z =>
        change x.2.val = z.2.val at h
        have hK : x.1 = z.1 := Subtype.ext
          (x.2.property.symm.trans ((congrArg G.connectedComponentMk h).trans z.2.property))
        obtain ⟨K, p⟩ := x
        obtain ⟨L, q⟩ := z
        change K = L at hK
        subst L
        exact congrArg Sum.inl (congrArg (Sigma.mk K) (Subtype.ext h))
      | inr z =>
        change x.2.val = wpoint z at h
        exact (z.property ((congrArg (noncontactGraph v).connectedComponentMk
          ((hwpoint z).symm.trans (congrArg u h.symm))).trans (hinS x))).elim
    | inr x =>
      cases z with
      | inl z =>
        change wpoint x = z.2.val at h
        exact (x.property ((congrArg (noncontactGraph v).connectedComponentMk
          ((hwpoint x).symm.trans (congrArg u h))).trans (hinS z))).elim
      | inr z =>
        change wpoint x = wpoint z at h
        exact congrArg Sum.inr (Subtype.ext
          ((hwpoint x).symm.trans ((congrArg u h).trans (hwpoint z))))
  have hpack := Fintype.card_le_of_injective pack hinj
  rw [Fintype.card_sum] at hpack
  have htwo (K : A) : 2 ≤ Fintype.card (block K) := by
    letI : Nonempty (block K) := K.val.connected_toSimpleGraph.nonempty
    obtain ⟨y, hy, he, _⟩ := (noncontactComponentMaxEigenvalue (v ∘ u) hsep' K.val).property
    rw [hcrit K] at he
    exact critical_block_card_ge_two (fun p : block K => (v ∘ u) p) y hy he
  have hsize : 2 * A.card ≤ Fintype.card (Sigma block) := by
    rw [Fintype.card_sigma]
    calc
      2 * A.card = ∑ _ : A, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ K : A, Fintype.card (block K) := Finset.sum_le_sum (fun K _ => htwo K)
  exact (Nat.add_le_add_right hsize _).trans hpack

open Classical in
/-- Counting (ii) and (iv) for the sphere of a connected critical subset of a
supercritical component. The weights are positive and normalized to sum to one.
The last inequality states `i ≥ n − 2d + w` without truncated subtraction. -/
theorem critical_sphere_component_counts [Nonempty β] [FiniteDimensional ℝ E]
    (v : α → E) (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val)
    (u : β ↪ α) (hu : ∀ p, (noncontactGraph v).connectedComponentMk (u p) = S)
    (hcon : PositiveConnected (noncontactMatrix (v ∘ u)))
    (y : β → ℝ) (hy : ∑ p, y p = 1) (hpos : ∀ p, 0 < y p)
    (he : RowEigen (noncontactMatrix (v ∘ u)) y 1) :
    let c := weightedCenter (v ∘ u) y
    let Z := {p : α // ‖v p - c‖ ^ 2 = 1 / 2}
    let R := {p : α // ‖v p - c‖ ^ 2 ≠ 1 / 2}
    let W := {p : α // (noncontactGraph v).connectedComponentMk p ≠ S}
    letI : Fintype Z := Fintype.ofFinite Z
    letI : Fintype R := Fintype.ofFinite R
    letI : Fintype W := Fintype.ofFinite W
    let points : Z → E := fun p => v p.val
    let hsepZ : ∀ p q, p ≠ q → 1 ≤ ‖points p - points q‖ :=
      fun p q h => hsep p.val q.val (fun hpq => h (Subtype.ext hpq))
    letI : Fintype (noncontactGraph points).ConnectedComponent := Fintype.ofFinite _
    let a := (Finset.univ.filter fun K =>
      (noncontactComponentMaxEigenvalue points hsepZ K).val = 1).card
    (∀ K, (noncontactComponentMaxEigenvalue points hsepZ K).val ≤ 1) ∧
    0 < a ∧ Fintype.card α - finrank ℝ E - Fintype.card R ≤ a ∧
    (∀ K, (noncontactComponentMaxEigenvalue points hsepZ K).val = 1 →
      ∀ p : K, (noncontactGraph v).connectedComponentMk p.val.val = S) ∧
    Fintype.card α + Fintype.card W ≤ 2 * finrank ℝ E + Fintype.card R := by
  classical
  dsimp only
  let c := weightedCenter (v ∘ u) y
  let Z := {p : α // ‖v p - c‖ ^ 2 = 1 / 2}
  let R := {p : α // ‖v p - c‖ ^ 2 ≠ 1 / 2}
  let W := {p : α // (noncontactGraph v).connectedComponentMk p ≠ S}
  letI : Fintype Z := Fintype.ofFinite Z
  letI : Fintype R := Fintype.ofFinite R
  letI : Fintype W := Fintype.ofFinite W
  let z : Z ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let points := v ∘ z
  let hsepZ : ∀ p q, p ≠ q → 1 ≤ ‖points p - points q‖ :=
    fun p q h => hsep p.val q.val (fun hpq => h (Subtype.ext hpq))
  letI : Fintype (noncontactGraph points).ConnectedComponent := Fintype.ofFinite _
  let a := (Finset.univ.filter fun K =>
    (noncontactComponentMaxEigenvalue points hsepZ K).val = 1).card
  have hrow (p : β) : (∑ q, distanceKernel (v ∘ u) p q * y q) = 0 := by
    simpa only [sub_self, zero_mul] using distanceKernel_eigen_of_noncontact (v ∘ u) y 1 he p
  let e : β ↪ Z := ⟨fun p => ⟨u p, (critical_center (v ∘ u) y hy hrow).2 p⟩,
    fun p q h => u.injective (congrArg Subtype.val h)⟩
  have hle := sphere_component_maxEigenvalue_le_one points hsepZ c (fun p => p.property)
  obtain ⟨K, hK⟩ := noncontact_exists_critical_component_of_embedding
    points e hsepZ hle hcon y hpos he
  have ha : 0 < a := Finset.card_pos.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩⟩
  have hcount : Fintype.card Z - finrank ℝ E ≤ a :=
    (critical_component_count_of_no_super points hsepZ hle (Or.inl ha)).1
  have hcontain := noncontact_restricted_critical_component_subset v z hsep hsepZ S hsuper
  have hW (p : α) (hp : (noncontactGraph v).connectedComponentMk p ≠ S) : ∃ q, z q = p :=
    ⟨⟨p, outside_component_on_critical_sphere v hsep S u hu y hy hrow p hp⟩, rfl⟩
  have hpack : 2 * a + Fintype.card W ≤ Fintype.card Z :=
    noncontact_restricted_critical_component_packing v z hsep hsepZ S hsuper hW
  let split : Z ⊕ R ≃ α :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun p => if h : ‖v p - c‖ ^ 2 = 1 / 2 then Sum.inl ⟨p, h⟩ else Sum.inr ⟨p, h⟩
      left_inv := by
        intro p
        cases p with
        | inl p =>
          change (if h : ‖v p.val - c‖ ^ 2 = 1 / 2 then Sum.inl (⟨p.val, h⟩ : Z)
            else Sum.inr (⟨p.val, h⟩ : R)) = Sum.inl p
          rw [dif_pos p.property]
        | inr p =>
          change (if h : ‖v p.val - c‖ ^ 2 = 1 / 2 then Sum.inl (⟨p.val, h⟩ : Z)
            else Sum.inr (⟨p.val, h⟩ : R)) = Sum.inr p
          rw [dif_neg p.property]
      right_inv := by
        intro p
        dsimp only
        split <;> rfl }
  have hsplit := Fintype.card_congr split
  rw [Fintype.card_sum] at hsplit
  refine ⟨hle, ha, ?_, hcontain, ?_⟩
  · change Fintype.card α - finrank ℝ E - Fintype.card R ≤ a
    omega
  · change Fintype.card α + Fintype.card W ≤ 2 * finrank ℝ E + Fintype.card R
    omega

end Erdos1084

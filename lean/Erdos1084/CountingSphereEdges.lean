module

public import Erdos1084.CountingEdges

@[expose] public section

/-! Counting lemma (v) for the noncontact graph and the critical sphere. -/
namespace Erdos1084

open scoped Finset
open Module (finrank)

variable {α β E : Type*} [Fintype α] [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A configuration with a supercritical component has a vertex off every
sphere of squared radius one half. -/
theorem exists_off_sphere_of_supercritical_component (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val) (c : E) :
    ∃ r : α, ‖v r - c‖ ^ 2 ≠ 1 / 2 := by
  by_contra! hsphere
  exact (not_lt_of_ge (sphere_component_maxEigenvalue_le_one v hsep c hsphere S)) hsuper

set_option maxHeartbeats 600000 in
open Classical in
/-- Counting (v) for the sphere centered at the weighted center of a critical
subset of the supercritical component. The last summand is natural subtraction,
giving the nonnegative correction in the manuscript. -/
theorem critical_sphere_edge_count [FiniteDimensional ℝ E]
    (v : α → E) (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val)
    (u : β ↪ α) (hu : ∀ p, (noncontactGraph v).connectedComponentMk (u p) = S)
    (y : β → ℝ) (hy : ∑ p, y p = 1)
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
    (Fintype.card R - 1) * a + (Fintype.card α - Fintype.card R - Fintype.card W) +
      (Fintype.card R + Fintype.card W - (finrank ℝ E + 1)) ≤
      (noncontactGraph v).edgeFinset.card := by
  classical
  dsimp only
  let c := weightedCenter (v ∘ u) y
  let G := noncontactGraph v
  let Z : Set α := {p | ‖v p - c‖ ^ 2 = 1 / 2}
  let Rset : Set α := {p | ‖v p - c‖ ^ 2 ≠ 1 / 2}
  let Wset : Set α := {p | G.connectedComponentMk p ≠ S}
  let : Fintype Z := Fintype.ofFinite _
  let : Fintype Rset := Fintype.ofFinite _
  let : Fintype Wset := Fintype.ofFinite _
  let R := Rset.toFinset
  let W := Wset.toFinset
  let B := Finset.univ.filter fun p => p ∈ Z ∧ G.connectedComponentMk p = S
  let z : Z ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let points : Z → E := fun p => v p.val
  let hsepZ : ∀ p q, p ≠ q → 1 ≤ ‖points p - points q‖ :=
    fun p q h => hsep p.val q.val (fun hpq => h (Subtype.ext hpq))
  let H := G.induce Z
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let lam (K : H.ConnectedComponent) := (noncontactComponentMaxEigenvalue points hsepZ K).val
  let A : Finset H.ConnectedComponent := Finset.univ.filter fun K => lam K = 1
  let U : Finset H.ConnectedComponent := Finset.univ.filter fun K =>
    lam K < 1 ∧ ∀ p : K, G.connectedComponentMk p.val.val = S
  have hrow (p : β) : (∑ q, distanceKernel (v ∘ u) p q * y q) = 0 := by
    simpa only [sub_self, zero_mul] using distanceKernel_eigen_of_noncontact (v ∘ u) y 1 he p
  have hWZ (p : α) (hp : G.connectedComponentMk p ≠ S) : p ∈ Z :=
    outside_component_on_critical_sphere v hsep S u hu y hy hrow p hp
  have hRmem {p : α} : p ∈ R ↔ p ∉ Z := Set.mem_toFinset
  have hWmem {p : α} : p ∈ W ↔ G.connectedComponentMk p ≠ S := Set.mem_toFinset
  have hBmem {p : α} : p ∈ B ↔ p ∈ Z ∧ G.connectedComponentMk p = S := by
    simp [B]
  obtain ⟨r, hr⟩ := exists_off_sphere_of_supercritical_component v hsep S hsuper c
  have hrS : G.connectedComponentMk r = S := by
    by_contra h
    exact hr (hWZ r h)
  have hR : R.Nonempty := ⟨r, hRmem.mpr hr⟩
  have hBW : Disjoint B W := Finset.disjoint_left.mpr fun _ hb hw =>
    hWmem.mp hw (hBmem.mp hb).2
  have hRW : Disjoint R W := Finset.disjoint_left.mpr fun p hp hw =>
    hRmem.mp hp (hWZ p (hWmem.mp hw))
  have hpart : B ∪ (R ∪ W) = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hs : G.connectedComponentMk p = S
    · by_cases hz : p ∈ Z
      · exact Or.inl (hBmem.mpr ⟨hz, hs⟩)
      · exact Or.inr (Or.inl (hRmem.mpr hz))
    · exact Or.inr (Or.inr (hWmem.mpr hs))
  have hA {K : H.ConnectedComponent} (hK : K ∈ A) : lam K = 1 :=
    (Finset.mem_filter.mp hK).2
  have hU {K : H.ConnectedComponent} (hK : K ∈ U) :
      lam K < 1 ∧ ∀ p : K, G.connectedComponentMk p.val.val = S :=
    (Finset.mem_filter.mp hK).2
  have hAU : Disjoint A U := Finset.disjoint_left.mpr fun _ hka hku =>
    (ne_of_lt (hU hku).1) (hA hka)
  have hcover (b : Z) (hb : b.val ∈ B) : H.connectedComponentMk b ∈ A ∪ U := by
    let K := H.connectedComponentMk b
    have hle : lam K ≤ 1 :=
      sphere_component_maxEigenvalue_le_one points hsepZ c (fun p => p.property) K
    rcases lt_or_eq_of_le hle with hlt | heq
    · refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt, fun p => ?_⟩))
      exact (noncontact_restricted_component_subset v z K p ⟨b, rfl⟩).trans
        (hBmem.mp hb).2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
  have hinside (K : H.ConnectedComponent) (hK : K ∈ A ∪ U) (b : K) : b.val.val ∈ B := by
    refine hBmem.mpr ⟨b.val.property, ?_⟩
    rcases Finset.mem_union.mp hK with ha | hu'
    · exact noncontact_restricted_critical_component_subset v z hsep hsepZ S hsuper K (hA ha) b
    · exact (hU hu').2 b
  have hsub (K : H.ConnectedComponent) (hK : K ∈ U) :
      ∃ (x : R) (q : K), G.Adj x.val q.val.val := by
    obtain ⟨p⟩ := K.connected_toSimpleGraph.nonempty
    have hreach : G.Reachable p.val.val r :=
      SimpleGraph.ConnectedComponent.exact (((hU hK).2 p).trans hrS.symm)
    obtain ⟨q, x, hx, hadj⟩ := induced_component_adj_compl G Z K p hr hreach
    exact ⟨⟨x, hRmem.mpr hx⟩, q, hadj⟩
  have hcrit (x : R) (K : A) : ∃ q : K.val, G.Adj x.val q.val.val := by
    obtain ⟨_, _, _, _, _, hadj⟩ :=
      critical_sphere_component_center_and_adj v hsep c K.val (hA K.property)
    exact hadj x.val (hRmem.mp x.property)
  have hind (I : Finset α) (_ : I ⊆ R ∪ W)
      (hI : ∀ x ∈ I, ∀ q ∈ I, ¬ G.Adj x q) : I.card ≤ finrank ℝ E + 1 := by
    rw [← Fintype.card_coe]
    apply unit_equidistant_card_le (fun p : I => v p.val)
    intro p q hpq
    have hnot : ¬ 1 < ‖v p.val - v q.val‖ := hI p.val p.property q.val q.property
    exact le_antisymm (le_of_not_gt hnot) (hsep p.val q.val (fun h => hpq (Subtype.ext h)))
  have hcount := four_family_edge_count G Z R B W A U (finrank ℝ E + 1) hR
    (fun _ hx => hRmem.mp hx) (fun _ hb => (hBmem.mp hb).1)
    hBW hRW hpart hAU hcover hinside hsub hcrit hind
  rw [show R.card = Fintype.card Rset from Set.toFinset_card Rset,
    show W.card = Fintype.card Wset from Set.toFinset_card Wset] at hcount
  exact hcount

end Erdos1084

module

public import Erdos1084.CountingSphereEdges
public import Erdos1084.RemovalProcess
public import Erdos1084.WComponents

@[expose] public section

/-! The removal and counting argument in Theorem 1(i), through the critical pairs. -/

namespace Erdos1084

open SimpleGraph
open Module (finrank)
open scoped Finset

/-- The recurrence guard in Theorem 1(i), in both the finite and infinite ranges. -/
theorem T_le_sub_two_of_ten_le (d w : ℕ) (hd : 10 ≤ d) (hw : 3 * w ≤ 2 * d) :
    T d w ≤ d - 2 := by
  by_cases h : d ≤ 21
  · exact finite_steps d w hd h hw
  · exact T_large d w (by omega) hw

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E]

private theorem outside_component_card (v : α → E)
    (S : (noncontactGraph v).ConnectedComponent) :
    letI : Fintype {p : α // (noncontactGraph v).connectedComponentMk p ≠ S} :=
      Fintype.ofFinite _
    Fintype.card {p : α // (noncontactGraph v).connectedComponentMk p ≠ S} =
      Fintype.card α - S.supp.ncard := by
  classical
  let W := {p : α // (noncontactGraph v).connectedComponentMk p ≠ S}
  let W' := {p : α // p ∉ S.supp}
  let : Fintype W := Fintype.ofFinite _
  let : Fintype W' := Fintype.ofFinite _
  let : Fintype S.supp := Fintype.ofFinite _
  change Fintype.card W = _
  calc
    Fintype.card W = Fintype.card W' :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun p => not_congr (S.mem_supp_iff p).symm)
    _ = _ := by
      rw [show Fintype.card W' = Fintype.card α - Fintype.card S.supp from
        Fintype.card_subtype_compl (fun p => p ∈ S.supp)]
      simp only [Set.ncard_eq_toFinset_card', Set.toFinset_card]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lemma 11 leaves at least `d + 4` points. A critical component of the
remainder lies entirely in the original supercritical component. -/
theorem noncontact_removal_critical_component (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hd : 10 ≤ finrank ℝ E) (hsize : Fintype.card α = 2 * finrank ℝ E + 3)
    (hedges : (noncontactGraph v).edgeSet.ncard ≤ 4 * finrank ℝ E + 2)
    (S : (noncontactGraph v).ConnectedComponent)
    (hS : 1 < (noncontactComponentMaxEigenvalue v hv S).val) :
    let d := finrank ℝ E
    let w := Fintype.card α - S.supp.ncard
    ∃ I : Finset α, (↑I : Set α) ⊆ S.supp ∧ I.card ≤ T d w + 1 ∧ T d w ≤ d - 2 ∧
      NoncontactNoSupercriticalAfter v hv I ∧
      (let Q := {p : α // p ∉ I}
       letI : Fintype Q := Fintype.ofFinite _
       let e : Q ↪ α := Function.Embedding.subtype _
       let hQ : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖ :=
         fun p q hpq => hv (e p) (e q) (fun h => hpq (e.injective h))
       d + 4 ≤ Fintype.card Q ∧
         ∃ C : (noncontactGraph (v ∘ e)).ConnectedComponent,
           (noncontactComponentMaxEigenvalue (v ∘ e) hQ C).val = 1 ∧
           ∀ p : C, (noncontactGraph v).connectedComponentMk (e p) = S) := by
  classical
  dsimp only
  have hw := three_mul_w_le_two_mul_d_of_supercritical_component v hv hsize S hS
  dsimp only at hw
  rw [outside_component_card v S] at hw
  have hT := T_le_sub_two_of_ten_le _ _ hd hw
  obtain ⟨I, hI, hcard, hstop⟩ := noncontact_removal_process v hv hsize hedges S hS hT
  refine ⟨I, hI, hcard, hT, hstop, ?_⟩
  let Q := {p : α // p ∉ I}
  let : Fintype Q := Fintype.ofFinite _
  let e : Q ↪ α := Function.Embedding.subtype _
  let hQ : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖ :=
    fun p q hpq => hv (e p) (e q) (fun h => hpq (e.injective h))
  have hQcard : Fintype.card Q = Fintype.card α - I.card := by
    change Fintype.card {p : α // p ∉ I} = Fintype.card α - I.card
    rw [Fintype.card_subtype_compl (fun p => p ∈ I), Fintype.card_coe]
  have hlarge : finrank ℝ E + 4 ≤ Fintype.card Q := by omega
  have hle : ∀ K, (noncontactComponentMaxEigenvalue (v ∘ e) hQ K).val ≤ 1 := hstop
  let : Fintype (noncontactGraph (v ∘ e)).ConnectedComponent := Fintype.ofFinite _
  have hpos := (critical_component_count_of_no_super (v ∘ e) hQ hle
    (Or.inr (show finrank ℝ E + 2 ≤ Fintype.card Q by omega))).2
  obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
  have hcrit := (Finset.mem_filter.mp hC).2
  exact ⟨hlarge, C, hcrit,
    noncontact_restricted_critical_component_subset v e hv hQ S hS C hcrit⟩

open Classical in
/-- The center from a critical component of the remainder gives the counting
inputs in Theorem 1(i). The sphere is taken in the original configuration. -/
theorem noncontact_critical_sphere_counting_inputs (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hd : 10 ≤ finrank ℝ E) (hsize : Fintype.card α = 2 * finrank ℝ E + 3)
    (hedges : (noncontactGraph v).edgeSet.ncard ≤ 4 * finrank ℝ E + 2)
    (S : (noncontactGraph v).ConnectedComponent)
    (hS : 1 < (noncontactComponentMaxEigenvalue v hv S).val) :
    let d := finrank ℝ E
    let w := Fintype.card α - S.supp.ncard
    ∃ (I : Finset α) (c : E),
      let Z := {p : α // ‖v p - c‖ ^ 2 = 1 / 2}
      let R := {p : α // ‖v p - c‖ ^ 2 ≠ 1 / 2}
      letI : Fintype Z := Fintype.ofFinite _
      letI : Fintype R := Fintype.ofFinite _
      let z : Z → E := fun p => v p.val
      let hZ : ∀ p q, p ≠ q → 1 ≤ ‖z p - z q‖ :=
        fun p q hpq => hv p.val q.val (fun h => hpq (Subtype.ext h))
      letI : Fintype (noncontactGraph z).ConnectedComponent := Fintype.ofFinite _
      let i := Fintype.card R
      let a := (Finset.univ.filter fun K =>
        (noncontactComponentMaxEigenvalue z hZ K).val = 1).card
      (∀ p : R, p.val ∈ I) ∧ i ≤ I.card ∧ I.card ≤ T d w + 1 ∧ T d w ≤ d - 2 ∧
        3 + w ≤ i ∧ d + 3 - i ≤ a ∧ G d w i ≤ (noncontactGraph v).edgeSet.ncard := by
  classical
  dsimp only
  let d := finrank ℝ E
  let w := Fintype.card α - S.supp.ncard
  obtain ⟨I, _, hIcard, hT, _, _, C, hC, hCS⟩ :=
    noncontact_removal_critical_component v hv hd hsize hedges S hS
  let Q := {p : α // p ∉ I}
  let : Fintype Q := Fintype.ofFinite _
  let e : Q ↪ α := Function.Embedding.subtype _
  let hQ : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖ :=
    fun p q hpq => hv (e p) (e q) (fun h => hpq (e.injective h))
  let C' : (noncontactGraph (v ∘ e)).ConnectedComponent := C
  let : Fintype C' := Fintype.ofFinite _
  let : Nonempty C' := C'.connected_toSimpleGraph.nonempty
  let u : C' ↪ α := (Function.Embedding.subtype _).trans e
  have hu : ∀ p : C', (noncontactGraph v).connectedComponentMk (u p) = S := hCS
  have hcon : PositiveConnected (noncontactMatrix (v ∘ u)) :=
    (noncontactGraph_component_blocks (v ∘ e) hQ).2.2 C'
  obtain ⟨x, hx, he, _⟩ := (noncontactComponentMaxEigenvalue (v ∘ e) hQ C').property
  have hcrit : (noncontactComponentMaxEigenvalue (v ∘ e) hQ C').val = 1 := hC
  rw [hcrit] at he
  obtain ⟨y, hy, hypos, hrow⟩ := normalized_critical_weights (v ∘ u) x hx he
  have hrowN : RowEigen (noncontactMatrix (v ∘ u)) y 1 := by
    intro p
    have hr := hrow p
    rw [distanceKernel_row_eq_sub_noncontact] at hr
    linarith
  let c := weightedCenter (v ∘ u) y
  let Z := {p : α // ‖v p - c‖ ^ 2 = 1 / 2}
  let R := {p : α // ‖v p - c‖ ^ 2 ≠ 1 / 2}
  let W := {p : α // (noncontactGraph v).connectedComponentMk p ≠ S}
  let : Fintype Z := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  let : Fintype W := Fintype.ofFinite _
  let z : Z → E := fun p => v p.val
  let hZ : ∀ p q, p ≠ q → 1 ≤ ‖z p - z q‖ :=
    fun p q hpq => hv p.val q.val (fun h => hpq (Subtype.ext h))
  let : Fintype (noncontactGraph z).ConnectedComponent := Fintype.ofFinite _
  let i := Fintype.card R
  let a := (Finset.univ.filter fun K =>
    (noncontactComponentMaxEigenvalue z hZ K).val = 1).card
  have hQZ (p : Q) : ‖(v ∘ e) p - c‖ ^ 2 = 1 / 2 := by
    by_cases hp : (noncontactGraph (v ∘ e)).connectedComponentMk p = C'
    · exact (critical_center (v ∘ u) y hy hrow).2 ⟨p, hp⟩
    · exact outside_component_on_critical_sphere (v ∘ e) hQ C'
        (fun q : C' => q.val) (fun q => q.property) y hy hrow p hp
  have hRI (p : R) : p.val ∈ I := by
    by_contra hp
    exact p.property (hQZ ⟨p.val, hp⟩)
  have hiI : i ≤ I.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun p : R => (⟨p.val, hRI p⟩ : I))
      (fun p q h => Subtype.ext (congrArg (fun r : I => r.val) h))
  have hw : Fintype.card W = w := outside_component_card v S
  obtain ⟨_, _, ha, _, hi⟩ :=
    critical_sphere_component_counts v hv S hS u hu hcon y hy hypos hrowN
  change Fintype.card α - d - i ≤ a at ha
  change Fintype.card α + Fintype.card W ≤ 2 * d + i at hi
  rw [hw] at hi
  have hia : 3 + w ≤ i := by omega
  have halower : d + 3 - i ≤ a := by omega
  have hcount := critical_sphere_edge_count v hv S hS u hu y hy hrowN
  change (i - 1) * a + (Fintype.card α - i - Fintype.card W) +
    (i + Fintype.card W - (d + 1)) ≤ (noncontactGraph v).edgeFinset.card at hcount
  rw [hw] at hcount
  simp only [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card'] at hcount
  have hbase : (i - 1) * (d + 3 - i) + (2 * d + 3 - i - w) +
      (i + w - (d + 1)) ≤ (noncontactGraph v).edgeSet.ncard := by
    rw [hsize] at hcount
    exact (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left (i - 1) halower) _) _).trans hcount
  have hiupper : i ≤ d - 1 := by omega
  have hwupper : i + w ≤ 2 * d + 3 := by omega
  have hG : G d w i ≤ (noncontactGraph v).edgeSet.ncard := by
    have hcast : ((i - 1 : ℕ) : ℤ) * ((d + 3 - i : ℕ) : ℤ) +
        ((2 * d + 3 - i - w : ℕ) : ℤ) + ((i + w - (d + 1) : ℕ) : ℤ) ≤
        ((noncontactGraph v).edgeSet.ncard : ℤ) := by exact_mod_cast hbase
    rw [G, baseG]
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_sub (by omega : i ≤ d + 3),
      Nat.cast_sub (by omega : w ≤ 2 * d + 3 - i),
      Nat.cast_sub (by omega : i ≤ 2 * d + 3)] at hcast
    push_cast at hcast
    have hmax : ((i + w - (d + 1) : ℕ) : ℤ) = max 0 ((i : ℤ) + w - d - 1) := by
      by_cases h : d + 1 ≤ i + w
      · rw [Nat.cast_sub h, max_eq_right (by omega)]
        push_cast
        ring
      · rw [Nat.sub_eq_zero_of_le (by omega : i + w ≤ d + 1), Nat.cast_zero,
          max_eq_left (by omega)]
    rw [hmax] at hcast
    exact hcast
  exact ⟨I, c, hRI, hiI, hIcard, hT, hia, halower, hG⟩

open Classical in
/-- Under the hypotheses of Theorem 1(i), the ambient supercritical component
contains every point. A sphere of squared radius one half leaves exactly three
points outside, and its noncontact components are exactly `d` critical pairs. -/
theorem noncontact_exists_sphere_with_critical_pairs (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hd : 10 ≤ finrank ℝ E) (hsize : Fintype.card α = 2 * finrank ℝ E + 3)
    (hedges : (noncontactGraph v).edgeSet.ncard ≤ 4 * finrank ℝ E + 2) :
    let d := finrank ℝ E
    ∃ S : (noncontactGraph v).ConnectedComponent,
      1 < (noncontactComponentMaxEigenvalue v hv S).val ∧ S.supp = Set.univ ∧
      ∃ c : E,
        let Z := {p : α // ‖v p - c‖ ^ 2 = 1 / 2}
        let R := {p : α // ‖v p - c‖ ^ 2 ≠ 1 / 2}
        letI : Fintype Z := Fintype.ofFinite _
        letI : Fintype R := Fintype.ofFinite _
        let z : Z → E := fun p => v p.val
        let hZ : ∀ p q, p ≠ q → 1 ≤ ‖z p - z q‖ :=
          fun p q hpq => hv p.val q.val (fun h => hpq (Subtype.ext h))
        letI : Fintype (noncontactGraph z).ConnectedComponent := Fintype.ofFinite _
        Fintype.card R = 3 ∧ Fintype.card Z = 2 * d ∧
          Fintype.card (noncontactGraph z).ConnectedComponent = d ∧
          ∀ K : (noncontactGraph z).ConnectedComponent,
            letI : Fintype K := Fintype.ofFinite _
            (noncontactComponentMaxEigenvalue z hZ K).val = 1 ∧ Fintype.card K = 2 := by
  classical
  let d := finrank ℝ E
  obtain ⟨S, hS, _⟩ := existsUnique_supercritical_component_of_card_eq_two_mul_add_three
    v hv hsize
  let w := Fintype.card α - S.supp.ncard
  have hw := three_mul_w_le_two_mul_d_of_supercritical_component v hv hsize S hS
  dsimp only at hw
  rw [outside_component_card v S] at hw
  obtain ⟨I, c, _, hiI, hIcard, hT, hi_lower, ha, hG⟩ :=
    noncontact_critical_sphere_counting_inputs v hv hd hsize hedges S hS
  let Z := {p : α // ‖v p - c‖ ^ 2 = 1 / 2}
  let R := {p : α // ‖v p - c‖ ^ 2 ≠ 1 / 2}
  let : Fintype Z := Fintype.ofFinite _
  let : Fintype R := Fintype.ofFinite _
  let z : Z → E := fun p => v p.val
  let hZ : ∀ p q, p ≠ q → 1 ≤ ‖z p - z q‖ :=
    fun p q hpq => hv p.val q.val (fun h => hpq (Subtype.ext h))
  let H := noncontactGraph z
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let (K : H.ConnectedComponent) : Fintype K := Fintype.ofFinite _
  let i := Fintype.card R
  let lam (K : H.ConnectedComponent) := (noncontactComponentMaxEigenvalue z hZ K).val
  let A := Finset.univ.filter fun K => lam K = 1
  change i ≤ I.card at hiI
  change I.card ≤ T d w + 1 at hIcard
  change T d w ≤ d - 2 at hT
  change 3 + w ≤ i at hi_lower
  change d + 3 - i ≤ A.card at ha
  change G d w i ≤ (noncontactGraph v).edgeSet.ncard at hG
  have hi_upper : i ≤ T d w + 1 := hiI.trans hIcard
  have hexception : w = 0 ∧ i = 3 := by
    by_contra! hne
    have hne' : w ≠ 0 ∨ i ≠ 3 := by omega
    have hbound : 4 * (d : ℤ) + 3 ≤ G d w i := by
      by_cases h : d ≤ 21
      · exact finite_edges d w i hd h hw hi_lower hi_upper hne'
      · exact large_edges d w i (by omega) (by omega) (by exact_mod_cast hw)
          (by exact_mod_cast hi_lower) (by omega)
          (by exact_mod_cast hne')
    have ht : ((noncontactGraph v).edgeSet.ncard : ℤ) ≤ 4 * (d : ℤ) + 2 := by
      exact_mod_cast hedges
    omega
  obtain ⟨hwzero, hi3⟩ := hexception
  let W := {p : α // (noncontactGraph v).connectedComponentMk p ≠ S}
  let : Fintype W := Fintype.ofFinite _
  have hWzero : Fintype.card W = 0 := (outside_component_card v S).trans hwzero
  have hWempty := Fintype.card_eq_zero_iff.mp hWzero
  have hSall : S.supp = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true, S.mem_supp_iff]
    by_contra hp
    exact hWempty.false ⟨p, hp⟩
  have hZsize : Fintype.card Z = 2 * d := by
    have hsplit : i = Fintype.card α - Fintype.card Z :=
      Fintype.card_subtype_compl (fun p : α => ‖v p - c‖ ^ 2 = 1 / 2)
    omega
  have hdlower : d ≤ A.card := by omega
  let contribution (K : H.ConnectedComponent) : ℕ := if lam K = 1 then 2 else 0
  have hterm (K : H.ConnectedComponent) : contribution K ≤ Fintype.card K := by
    by_cases hK : lam K = 1
    · let : Nonempty K := K.connected_toSimpleGraph.nonempty
      obtain ⟨x, hx, he, _⟩ := (noncontactComponentMaxEigenvalue z hZ K).property
      change RowEigen (noncontactMatrix (fun p : K => z p)) x (lam K) at he
      rw [hK] at he
      simpa [contribution, hK] using
        critical_block_card_ge_two (fun p : K => z p) x hx he
    · simp [contribution, hK]
  have hsum : (∑ K : H.ConnectedComponent, Fintype.card K) = 2 * d := by
    rw [← Fintype.card_sigma, ← Fintype.card_congr H.verticesEquivSigmaConnectedComponent]
    exact hZsize
  have hcontribution : (∑ K : H.ConnectedComponent, contribution K) = 2 * A.card := by
    rw [show (∑ K : H.ConnectedComponent, contribution K) = ∑ _ ∈ A, (2 : ℕ) from
      (Finset.sum_filter (s := Finset.univ) (fun K => lam K = 1) (fun _ => (2 : ℕ))).symm]
    simp [Nat.mul_comm]
  have hAle : 2 * A.card ≤ 2 * d := by
    rw [← hcontribution, ← hsum]
    exact Finset.sum_le_sum (fun K _ => hterm K)
  have hAd : A.card = d := by omega
  have hterms_eq (K : H.ConnectedComponent) : contribution K = Fintype.card K := by
    by_contra hne
    have hlt : (∑ L : H.ConnectedComponent, contribution L) <
        ∑ L : H.ConnectedComponent, Fintype.card L :=
      Finset.sum_lt_sum (fun L _ => hterm L)
        ⟨K, Finset.mem_univ _, lt_of_le_of_ne (hterm K) hne⟩
    rw [hcontribution, hsum, hAd] at hlt
    exact (lt_irrefl _) hlt
  have hcrit (K : H.ConnectedComponent) : lam K = 1 := by
    by_contra hne
    have hz : Fintype.card K = 0 := by simpa [contribution, hne] using (hterms_eq K).symm
    exact (Fintype.card_eq_zero_iff.mp hz).false (Classical.choice K.connected_toSimpleGraph.nonempty)
  have hAu : A = Finset.univ := Finset.filter_eq_self.mpr fun K _ => hcrit K
  have hnum : Fintype.card H.ConnectedComponent = d := by
    rw [hAu, Finset.card_univ] at hAd
    exact hAd
  refine ⟨S, hS, hSall, c, hi3, hZsize, hnum, fun K => ⟨hcrit K, ?_⟩⟩
  simpa [contribution, hcrit K] using (hterms_eq K).symm

end Erdos1084

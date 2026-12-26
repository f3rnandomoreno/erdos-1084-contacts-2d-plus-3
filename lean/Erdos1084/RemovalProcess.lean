module

public import Erdos1084.RemovalStep
public import Erdos1084.RemovalStop

@[expose] public section

/-! Iteration of the central-block removal process in Lemma 11. -/

namespace Erdos1084

open SimpleGraph
open Module (finrank)

variable {α β E : Type*} [Fintype α] [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If all components have maximal eigenvalue at most one, the same holds
after any restriction of the point set. -/
theorem noncontact_no_supercritical_of_embedding (v : α → E) (e : β ↪ α)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hw : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖)
    (h : ∀ S, (noncontactComponentMaxEigenvalue v hv S).val ≤ 1) :
    ∀ K, (noncontactComponentMaxEigenvalue (v ∘ e) hw K).val ≤ 1 := by
  intro K
  obtain ⟨p⟩ := K.connected_toSimpleGraph.nonempty
  exact (noncontact_restricted_component_maxEigenvalue_le v e hv hw K p).trans (h _)

/-- The configuration on the complement of `I` has no supercritical component. -/
def NoncontactNoSupercriticalAfter (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (I : Finset α) : Prop :=
  letI : Fintype {p : α // p ∉ I} := Fintype.ofFinite _
  let e : {p : α // p ∉ I} ↪ α := Function.Embedding.subtype _
  let hw : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖ :=
    fun p q hpq => hv (e p) (e q) (fun h => hpq (e.injective h))
  ∀ K, (noncontactComponentMaxEigenvalue (v ∘ e) hw K).val ≤ 1

/-- Deleting `s` and then `J` in the survivor can be expressed as a single
deletion in the original index type. The union has exactly one more point. -/
theorem noncontact_flatten_deletions [DecidableEq α] (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (s : α)
    (J : Finset {p : α // p ≠ s}) :
    letI : Fintype {p : α // p ≠ s} := Fintype.ofFinite _
    let e : {p : α // p ≠ s} ↪ α := Function.Embedding.subtype _
    let hw : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖ :=
      fun p q hpq => hv (e p) (e q) (fun h => hpq (e.injective h))
    (insert s (J.map e)).card = J.card + 1 ∧
      (NoncontactNoSupercriticalAfter (v ∘ e) hw J →
        NoncontactNoSupercriticalAfter v hv (insert s (J.map e))) := by
  intro e hw
  constructor
  · rw [Finset.card_insert_of_notMem, Finset.card_map]
    intro hs
    obtain ⟨p, _, hp⟩ := Finset.mem_map.mp hs
    exact p.property hp
  · intro h
    let I := insert s (J.map e)
    let : Fintype {p : α // p ∉ I} := Fintype.ofFinite _
    let : Fintype {p : {q : α // q ≠ s} // p ∉ J} := Fintype.ofFinite _
    let f : {p : α // p ∉ I} ↪ {p : {q : α // q ≠ s} // p ∉ J} :=
      ⟨fun p => ⟨⟨p.val, fun hs => p.property (Finset.mem_insert.mpr (Or.inl hs))⟩,
        fun hp => p.property (Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr
          ⟨_, hp, rfl⟩)))⟩,
        fun a b hab => Subtype.ext (congrArg (fun q => q.val.val) hab)⟩
    exact noncontact_no_supercritical_of_embedding _ f _ _ h

/-- If robustness fails at `S`, some point of `S` can be removed so that
the entire remaining configuration has no supercritical component. -/
theorem noncontact_nonrobust_stops [DecidableEq α] (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent) (hrob : ¬ NoncontactRobust v hv S) :
    ∃ s : S, NoncontactNoSupercriticalAfter v hv {s.val} := by
  classical
  simp only [NoncontactRobust, not_forall, not_exists, not_lt] at hrob
  obtain ⟨s, hs⟩ := hrob
  let : Fintype {p : α // p ≠ s.val} := Fintype.ofFinite _
  let : Fintype {p : α // p ∉ ({s.val} : Finset α)} := Fintype.ofFinite _
  let e : {p : α // p ∉ ({s.val} : Finset α)} ↪ {p : α // p ≠ s.val} :=
    ⟨fun p => ⟨p.val, by simpa only [Finset.mem_singleton] using p.property⟩,
      fun a b hab => Subtype.ext (congrArg (fun q : {p : α // p ≠ s.val} => q.val) hab)⟩
  exact ⟨s, noncontact_no_supercritical_of_embedding _ e _ _ hs⟩

private theorem component_edge_ncard_le {G : SimpleGraph α} (S : G.ConnectedComponent) :
    S.toSimpleGraph.edgeSet.ncard ≤ G.edgeSet.ncard := by
  let f : S.toSimpleGraph →g G := ⟨Subtype.val, fun h => h⟩
  have hf : Function.Injective f := Subtype.val_injective
  exact (Set.ncard_image_of_injective _ (Sym2.map.injective hf)).symm.trans_le
    (Set.ncard_le_ncard f.image_edgeSet_subset)

/-- With `k` points already removed, the budget reserves enough dimension
to exclude nonpositive excess at every robust step. -/
private theorem removal_process_iterate [FiniteDimensional ℝ E] {d : ℕ}
    (hd : finrank ℝ E ≤ d) (fuel : ℕ)
    {α : Type*} [Fintype α] (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) {k : ℕ} {c b : ℤ}
    (hsize : Fintype.card α + k = 2*d + 3)
    (hbudget : k + stepsFuel fuel c b + 2 ≤ d) (hfuel : c ≤ (fuel : ℤ))
    (hbound : ∀ (S : (noncontactGraph v).ConnectedComponent),
      1 < (noncontactComponentMaxEigenvalue v hv S).val → NoncontactRobust v hv S →
      ∀ {B : S.toSimpleGraph.Subgraph}, IsBlock B → NoncontactCentral v hv S B →
        blockExcess B ≤ c ∧ (B.verts.ncard : ℤ) ≤ b) :
    ∃ I : Finset α, I.card ≤ stepsFuel fuel c b + 1 ∧
      (∀ S, 1 < (noncontactComponentMaxEigenvalue v hv S).val → (↑I : Set α) ⊆ S.supp) ∧
      NoncontactNoSupercriticalAfter v hv I := by
  classical
  induction fuel generalizing α k c b
  case' succ => rename_i fuel ih _
  all_goals
    by_cases hex : ∃ S, 1 < (noncontactComponentMaxEigenvalue v hv S).val
    swap
    · refine ⟨∅, by simp, by simp, ?_⟩
      unfold NoncontactNoSupercriticalAfter
      intro e hw
      exact noncontact_no_supercritical_of_embedding v e hv hw
        (fun S => le_of_not_gt fun hS => hex ⟨S, hS⟩)
    obtain ⟨S, hS⟩ := hex
    have hinside (I : Finset α) (hI : (↑I : Set α) ⊆ S.supp)
        (K : (noncontactGraph v).ConnectedComponent)
        (hK : 1 < (noncontactComponentMaxEigenvalue v hv K).val) : (↑I : Set α) ⊆ K.supp := by
      have heq : K = S := by
        by_contra hne
        exact (not_lt_of_ge hK.le)
          (noncontact_component_subcritical_of_ne_supercritical v hv S K hne hS)
      exact heq.symm ▸ hI
    by_cases hrob : NoncontactRobust v hv S
    swap
    · obtain ⟨s, hs⟩ := noncontact_nonrobust_stops v hv S hrob
      refine ⟨{s.val}, by simp, hinside _ ?_, hs⟩
      rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact s.property
    obtain ⟨B, hB, hcentral⟩ := exists_noncontact_central_block v hv S hS hrob
    have hexcess : 0 < blockExcess B := by
      by_contra! hnonpos
      have hupper := noncontact_central_block_affineRelation_finrank_le_of_excess_nonpos
        v hv S hS hB hcentral hnonpos
      have hlower := affineRelation_dimension v
      omega
    obtain ⟨hc, hb⟩ := hbound S hS hrob hB hcentral
  · have hbpos : (0 : ℤ) < b := by
      have hverts := (Set.ncard_pos (Set.toFinite _)).mpr hB.1.1.nonempty
      omega
    let c' := c - 1 - (2*c+b-1)/b
    have hstep : stepsFuel (fuel+1) c b = 1 + stepsFuel fuel c' (b-1) := by
      simp [stepsFuel, not_le.mpr (hexcess.trans_le hc), not_le.mpr hbpos, c']
    rw [hstep] at hbudget ⊢
    have hfuel' : c' ≤ (fuel : ℤ) := by
      have hquot : 0 ≤ (2*c+b-1)/b := Int.ediv_nonneg (by omega) hbpos.le
      dsimp [c']
      omega
    obtain ⟨s, _, hnext⟩ := noncontact_central_block_recurrence_step
      v hv S hS hrob hB hcentral hexcess.le hc hb
    let : Fintype {p : α // p ≠ s.val.val} := Fintype.ofFinite _
    let e : {p : α // p ≠ s.val.val} ↪ α := Function.Embedding.subtype _
    let hw : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖ :=
      fun p q hpq => hv (e p) (e q) (fun h => hpq (e.injective h))
    have hcard : Fintype.card {p : α // p ≠ s.val.val} + (k+1) = 2*d + 3 := by
      let : Fintype {p : α // p = s.val.val} := Fintype.ofFinite _
      rw [Fintype.card_subtype_compl (fun p => p = s.val.val), Fintype.card_subtype_eq]
      have hpos := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨s.val.val⟩)
      omega
    obtain ⟨J, hJcard, hJinside, hJstop⟩ := ih (v ∘ e) hw hcard (by omega) hfuel' hnext
    obtain ⟨D, hD, hDS, _⟩ := noncontact_robust_survivors v hv S hS hrob s.val
    obtain ⟨hcardI, hstopI⟩ := noncontact_flatten_deletions v hv s.val.val J
    refine ⟨insert s.val.val (J.map e), by rw [hcardI]; omega, hinside _ ?_, hstopI hJstop⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact s.val.property
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      exact (S.mem_supp_iff _).mpr (hDS ⟨q, hJinside D hD hq⟩)
  · omega

/-- Lemma 11. For an original supercritical component `S`, take `w` to be
the number of vertices outside `S`. If the recurrence takes at most `d - 2`
steps, at most `T d w + 1` deletions, all inside `S`, eliminate
supercritical components. -/
theorem noncontact_removal_process [FiniteDimensional ℝ E] (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hsize : Fintype.card α = 2 * finrank ℝ E + 3)
    (hedges : (noncontactGraph v).edgeSet.ncard ≤ 4 * finrank ℝ E + 2)
    (S : (noncontactGraph v).ConnectedComponent)
    (hS : 1 < (noncontactComponentMaxEigenvalue v hv S).val)
    (hsteps : T (finrank ℝ E) (Fintype.card α - S.supp.ncard) ≤ finrank ℝ E - 2) :
    ∃ I : Finset α, (↑I : Set α) ⊆ S.supp ∧
      I.card ≤ T (finrank ℝ E) (Fintype.card α - S.supp.ncard) + 1 ∧
      NoncontactNoSupercriticalAfter v hv I := by
  classical
  let d := finrank ℝ E
  let w := Fintype.card α - S.supp.ncard
  let c : ℤ := 2*(d : ℤ)+w-1
  let b : ℤ := 2*(d : ℤ)+3-w
  change Fintype.card α = 2*d + 3 at hsize
  change T d w ≤ d-2 at hsteps
  have hdim : 0 < d := by
    by_contra! h
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp
      (show finrank ℝ E = 0 from Nat.eq_zero_of_le_zero h)
    have hα : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨p, q, hpq⟩ := hα.exists_pair_ne
    have hsep := hv p q hpq
    rw [hsub.elim (v p) (v q), sub_self, norm_zero] at hsep
    norm_num at hsep
  have hTpos : 0 < T d w := by
    have hc : ¬ c ≤ 0 := by dsimp [c]; omega
    change 0 < stepsFuel (2*d+w) c b
    cases 2*d+w with
    | zero => simp [stepsFuel, hc]
    | succ fuel => by_cases hb : b ≤ 0 <;> simp [stepsFuel, hc, hb]
  -- Positivity of `T` lets the natural subtraction guard give an additive budget.
  have hbudget : 0 + stepsFuel (2*d+w) c b + 2 ≤ d := by
    change 0 + T d w + 2 ≤ d
    omega
  have hSsize : (S.supp.ncard : ℤ) = 2*(d : ℤ)+3-w := by
    have hle : S.supp.ncard ≤ Fintype.card α := by
      simpa only [Nat.card_eq_fintype_card] using S.supp.ncard_le_card
    have hw : S.supp.ncard + w = 2*d + 3 := (Nat.add_sub_of_le hle).trans hsize
    apply eq_sub_of_add_eq
    exact_mod_cast hw
  have hSedges : (S.toSimpleGraph.edgeSet.ncard : ℤ) ≤ 4*(d : ℤ)+2 := by
    exact_mod_cast (component_edge_ncard_le S).trans hedges
  have hbound (K : (noncontactGraph v).ConnectedComponent)
      (hK : 1 < (noncontactComponentMaxEigenvalue v hv K).val)
      (_ : NoncontactRobust v hv K) {B : K.toSimpleGraph.Subgraph}
      (hB : IsBlock B) (_ : NoncontactCentral v hv K B) :
      blockExcess B ≤ c ∧ (B.verts.ncard : ℤ) ≤ b := by
    have heq : K = S := by
      by_contra hne
      exact (not_lt_of_ge hK.le)
        (noncontact_component_subcritical_of_ne_supercritical v hv S K hne hS)
    subst K
    exact blockExcess_initial hB hSsize hSedges
  obtain ⟨I, hcard, hinside, hstop⟩ :=
    removal_process_iterate (le_refl d) (2*d+w) v hv (by simpa using hsize)
      hbudget (by dsimp [c]; omega) hbound
  exact ⟨I, hinside S hS, hcard, hstop⟩

end Erdos1084

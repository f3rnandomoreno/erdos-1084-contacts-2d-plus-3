module

public import Erdos1084.BlockExcess
public import Erdos1084.CentralBlockNullity

@[expose] public section

/-! The low-excess stopping case of the removal process in Lemma 11. -/

namespace Erdos1084

open SimpleGraph
open Module (finrank)

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem noncontact_component_nontrivial_of_supercritical (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hS : 1 < (noncontactComponentMaxEigenvalue v hv S).val) : Nontrivial S := by
  classical
  rcases subsingleton_or_nontrivial S with hsingle | hnontrivial
  · let : Subsingleton S := hsingle
    let : Fintype S := Fintype.ofFinite S
    obtain ⟨a⟩ := S.connected_toSimpleGraph.nonempty
    obtain ⟨y, hy, he, _⟩ := (noncontactComponentMaxEigenvalue v hv S).property
    have hrow := he a
    have hz (q : S) : noncontactMatrix (fun p : S => v p) a q = 0 := by
      rw [Subsingleton.elim q a]
      simp [noncontactMatrix]
    simp only [hz, zero_mul, Finset.sum_const_zero] at hrow
    exact (ne_of_gt (mul_pos (lt_trans zero_lt_one hS) (hy a)) hrow.symm).elim
  · exact hnontrivial

/-- A central block of nonpositive excess bounds the affine relation dimension
of the entire configuration by three. -/
theorem noncontact_central_block_affineRelation_finrank_le_of_excess_nonpos (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hS : 1 < (noncontactComponentMaxEigenvalue v hv S).val)
    {B : S.toSimpleGraph.Subgraph} (hB : IsBlock B) (hcentral : NoncontactCentral v hv S B)
    (hex : blockExcess B ≤ 0) : finrank ℝ (LinearMap.ker (affineRelationMap v)) ≤ 3 := by
  have hβ : cyclomaticNumber B ≤ 1 := by
    have := cyclomaticNumber_sub_one hB.1.1
    omega
  rcases hB.singleton_or_edge_or_cycle_of_cyclomaticNumber_le_one hβ with
    ⟨a, _, hisolated⟩ | ⟨a, b, hab, rfl⟩ | ⟨n, ⟨e⟩⟩
  · let : Nontrivial S := noncontact_component_nontrivial_of_supercritical v hv S hS
    obtain ⟨b, hab⟩ := S.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial a
    have hb : b ∈ S.toSimpleGraph.neighborSet a := hab
    rw [hisolated] at hb
    exact hb.elim
  · have hbound := noncontact_central_block_edge_affineRelation_finrank_le v hv S hB hcentral
      hS (a := a) (by simp) hab (fun q hq => by
        simpa only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] using hq)
    exact hbound.trans (by decide)
  · exact noncontact_central_block_cycle_affineRelation_finrank_le v hv S hB hcentral hS e

/-- After deleting at most `d - 2` points from the `2*d + 3` point
configuration, a central block of a surviving supercritical component has
positive excess. The survivor is indexed by the complement of the deletion set. -/
theorem noncontact_central_block_excess_pos_after_removals [FiniteDimensional ℝ E]
    (v : α → E) (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) {d : ℕ}
    (hd : finrank ℝ E ≤ d) (hsize : Fintype.card α = 2*d + 3)
    (I : Finset α) (hsteps : I.card + 2 ≤ d) :
    letI : Fintype {p : α // p ∉ I} := Fintype.ofFinite _
    let e : {p : α // p ∉ I} ↪ α := Function.Embedding.subtype _
    let hw : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖ :=
      fun p q hpq => hv (e p) (e q) (fun h => hpq (e.injective h))
    ∀ (S : (noncontactGraph (v ∘ e)).ConnectedComponent),
      1 < (noncontactComponentMaxEigenvalue (v ∘ e) hw S).val →
      ∀ {B : S.toSimpleGraph.Subgraph}, IsBlock B →
        NoncontactCentral (v ∘ e) hw S B → 0 < blockExcess B := by
  classical
  intro e hw S hS B hB hcentral
  have hcard : Fintype.card {p : α // p ∉ I} = Fintype.card α - I.card := by
    rw [Fintype.card_subtype_compl (fun p => p ∈ I), Fintype.card_coe]
  by_contra! hnonpos
  have hupper := noncontact_central_block_affineRelation_finrank_le_of_excess_nonpos
    (v ∘ e) hw S hS hB hcentral hnonpos
  have hlower := affineRelation_dimension (v ∘ e)
  rw [hcard] at hlower
  omega

end Erdos1084

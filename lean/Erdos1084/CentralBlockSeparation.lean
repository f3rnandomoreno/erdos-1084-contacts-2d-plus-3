module

public import Erdos1084.NoncontactCentralBlock

@[expose] public section

/-! Separating vertices outside a block and subcriticality in central-block lemma (a). -/

namespace Erdos1084

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem block_attachment_eq {B : G.Subgraph} (hB : IsBlock B)
    {C : (G.induce B.vertsᶜ).ConnectedComponent} (a b : C.supp)
    {u w : V} (hu : u ∈ B.verts) (hw : w ∈ B.verts)
    (hua : G.Adj u (a.val.val)) (hbw : G.Adj (b.val.val) w) : u = w := by
  classical
  by_contra huw
  let f : C.toSimpleGraph →g G :=
    { toFun := fun z => Subtype.val (Subtype.val z), map_rel' := id }
  obtain ⟨q⟩ := C.connected_toSimpleGraph.preconnected a b
  let outside : G.Walk a.val.val b.val.val := q.toPath.val.map f
  have hout : ∀ z ∈ outside.support, z ∉ B.verts := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (Walk.support_map f q.toPath.val ▸ hz)
    exact y.val.property
  have hpOutside : outside.IsPath :=
    q.toPath.property.map (f := f) (fun _ _ he => Subtype.ext (Subtype.ext he))
  let p : G.Walk u w := (outside.cons hua).concat hbw
  have hp : p.IsPath := (hpOutside.cons (fun hz => hout u hz hu)).concat
    (by simpa only [Walk.support_cons, List.mem_cons, not_or] using
      show w ≠ u ∧ w ∉ outside.support from ⟨Ne.symm huw, fun hz => hout w hz hw⟩) hbw
  obtain ⟨r⟩ := hB.1.1.preconnected ⟨w, hw⟩ ⟨u, hu⟩
  let inside : G.Walk w u := r.toPath.val.map B.hom
  have hin : ∀ z ∈ inside.support, z ∈ B.verts := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp (Walk.support_map B.hom r.toPath.val ▸ hz)
    exact y.property
  have hr : inside.IsPath := r.toPath.property.map (f := B.hom) Subtype.val_injective
  have hptail : p.support.tail = outside.support ++ [w] := by simp [p]
  have hwtail : w ∉ inside.support.tail := by
    have hn := hr.support_nodup
    rw [← inside.cons_tail_support, List.nodup_cons] at hn
    exact hn.1
  have hcycle : (p.append inside).IsCycle :=
    hp.isCycle_append hr (by
      rw [hptail, List.disjoint_left]
      intro z hz hz'
      rcases List.mem_append.mp hz with hz | hz
      · exact hout z hz (hin z (List.mem_of_mem_tail hz'))
      · rw [List.mem_singleton.mp hz] at hz'
        exact hwtail hz') (Or.inl (by simp [p]))
  have hsubset := hB.cycle_support_subset hcycle
    ⟨u, ⟨hu, (p.append inside).start_mem_support⟩,
      w, ⟨hw, p.support_subset_support_append_left inside p.end_mem_support⟩, huw⟩
  exact a.val.property (hsubset (p.support_subset_support_append_left inside
    (by simp [p, outside.start_mem_support])))

/-- In a connected finite graph, every vertex outside a block lies in a component
separated from the block by deleting a cut vertex of the block. The block has
a remaining vertex, which can be used to distinguish this component from
the component containing the rest of the block. -/
theorem IsBlock.exists_separating_cut [Finite V] {B : G.Subgraph} (hB : IsBlock B)
    (hconn : G.Connected) {x : V} (hx : x ∉ B.verts) :
    ∃ (u : V) (hxu : x ≠ u), u ∈ B.verts ∧ IsCutVertex G u ∧
      (∃ y : {z : V // z ≠ u}, y.val ∈ B.verts) ∧
      ∃ J : (G.induce {z | z ≠ u}).ConnectedComponent,
        (G.induce {z | z ≠ u}).connectedComponentMk ⟨x, hxu⟩ = J ∧
        ∀ z : J, z.val.val ∉ B.verts := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let C := (G.induce B.vertsᶜ).connectedComponentMk ⟨x, hx⟩
  obtain ⟨r, hr⟩ := hB.1.1.nonempty
  obtain ⟨anchor, u, hu, hua⟩ := induced_component_adj_compl G B.vertsᶜ C
    ⟨⟨x, hx⟩, rfl⟩ (r := r) (by simpa using hr) (hconn.preconnected x r)
  have huB : u ∈ B.verts := by simpa using hu
  have hxu : x ≠ u := fun h => hx (h ▸ huB)
  obtain ⟨y, hy, hyu⟩ : ∃ y ∈ B.verts, y ≠ u := by
    by_contra! h
    obtain ⟨K, hK, hKadj⟩ := exists_block_containing_edge hua
    have hBK : B ≤ K :=
      ⟨fun z hz => (h z hz).symm ▸ hKadj.fst_mem,
        fun {z w} hzw => (hzw.ne ((h z hzw.fst_mem).trans (h w hzw.snd_mem).symm)).elim⟩
    exact anchor.val.property ((hB.2 hK.1 hBK).1 hKadj.snd_mem)
  let G' := G.induce {z | z ≠ u}
  let x' : {z : V // z ≠ u} := ⟨x, hxu⟩
  let J := G'.connectedComponentMk x'
  have staysOutside (z : J) : z.val.val ∉ B.verts := by
    have hreach := ConnectedComponent.exact z.property.symm
    have hstep {a b : {z : V // z ≠ u}} (ha : ∃ q : C.supp, q.val.val = a.val)
        (hab : G'.Adj a b) : ∃ q : C.supp, q.val.val = b.val := by
      obtain ⟨q, hq⟩ := ha
      have hqb : G.Adj q.val.val b.val := hq ▸ hab
      by_cases hb : b.val ∈ B.verts
      · exact (b.property (block_attachment_eq hB anchor q huB hb hua hqb).symm).elim
      · have heq : (G.induce B.vertsᶜ).connectedComponentMk ⟨b.val, hb⟩ =
            (G.induce B.vertsᶜ).connectedComponentMk q.val :=
          ConnectedComponent.connectedComponentMk_eq_of_adj hqb.symm
        exact ⟨⟨⟨b.val, hb⟩, heq.trans q.property⟩, rfl⟩
    have hchain := (G'.reachable_iff_reflTransGen x' z.val).mp hreach
    have hex : ∃ q : C.supp, q.val.val = z.val.val := by
      generalize z.val = z' at hchain ⊢
      induction hchain with
      | refl => exact ⟨⟨⟨x, hx⟩, rfl⟩, rfl⟩
      | tail _ hab ih => exact hstep ih hab
    obtain ⟨q, hq⟩ := hex
    exact hq ▸ q.val.property
  refine ⟨u, hxu, huB, ?_, ⟨⟨y, hyu⟩, hy⟩, J, rfl, staysOutside⟩
  intro hconn'
  exact staysOutside ⟨⟨y, hyu⟩, ConnectedComponent.sound (hconn' _ x')⟩ hy

section Noncontact

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Part (a) of the central-block lemma. Centrality supplies the supercritical
component at the separating cut. The exterior component has strictly smaller
maximal eigenvalue than one. -/
theorem noncontact_central_block_exterior_subcritical (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent) {B : S.toSimpleGraph.Subgraph}
    (hB : IsBlock B)
    (hcentral : ∀ c : {s : S // IsCutVertex S.toSimpleGraph s}, c.val ∈ B.verts →
      letI : Fintype {p : α // p ≠ c.val.val} := Fintype.ofFinite _
      let u : {p : α // p ≠ c.val.val} ↪ α := Function.Embedding.subtype _
      let hsep' : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ u) p - (v ∘ u) q‖ :=
        fun p q hpq => hsep (u p) (u q) (fun h => hpq (u.injective h))
      ∃ D : (noncontactGraph (v ∘ u)).ConnectedComponent,
        1 < (noncontactComponentMaxEigenvalue (v ∘ u) hsep' D).val ∧
        ∀ x : {x : S // x ≠ c.val}, x.val ∈ B.verts →
          (noncontactGraph (v ∘ u)).connectedComponentMk
            (componentDeletionEmbedding S c.val x) = D)
    {x : S} (hx : x ∉ B.verts) :
    ∃ (s : S) (hxs : x ≠ s), s ∈ B.verts ∧ IsCutVertex S.toSimpleGraph s ∧
      ∃ J : (S.toSimpleGraph.induce {z | z ≠ s}).ConnectedComponent,
        (S.toSimpleGraph.induce {z | z ≠ s}).connectedComponentMk ⟨x, hxs⟩ = J ∧
        (∀ z : J, z.val.val ∉ B.verts) ∧
        letI : Fintype {z : S // z ≠ s} := Fintype.ofFinite _
        let e : {z : S // z ≠ s} ↪ α := (componentDeletionEmbedding S s).toEmbedding.trans
          (Function.Embedding.subtype _)
        let hsepJ : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖ :=
          fun p q hpq => hsep (e p) (e q) (fun h => hpq (e.injective h))
        (noncontactComponentMaxEigenvalue (v ∘ e) hsepJ J).val < 1 := by
  obtain ⟨s, hxs, hs, hcut, ⟨y, hy⟩, J, hxJ, hdisj⟩ :=
    hB.exists_separating_cut S.connected_toSimpleGraph hx
  refine ⟨s, hxs, hs, hcut, J, hxJ, hdisj, ?_⟩
  let : Fintype {z : S // z ≠ s} := Fintype.ofFinite _
  let : Fintype {p : α // p ≠ s.val} := Fintype.ofFinite _
  let u : {p : α // p ≠ s.val} ↪ α := Function.Embedding.subtype _
  let e := (componentDeletionEmbedding S s).toEmbedding
  let v' := v ∘ u
  let hsep' : ∀ p q, p ≠ q → 1 ≤ ‖v' p - v' q‖ :=
    fun p q hpq => hsep (u p) (u q) (fun h => hpq (u.injective h))
  obtain ⟨D, hD, hyD⟩ := hcentral ⟨s, hcut⟩ hs
  let x' : {z : S // z ≠ s} := ⟨x, hxs⟩
  let K := (noncontactGraph v').connectedComponentMk (e x')
  have hKinside (p : K) : (noncontactGraph v).connectedComponentMk p.val.val = S :=
    (noncontact_restricted_component_subset v u K p ⟨e x', rfl⟩).trans x.property
  obtain ⟨L, hL⟩ := exists_component_of_componentDeletion S s K hKinside
  have lift_mem {z : {z : S // z ≠ s}} (hz : e z ∈ K.supp) : z ∈ L.supp := by
    have himage := Set.mem_of_mem_of_subset hz (le_of_eq hL.symm)
    obtain ⟨w, hw, hwz⟩ := himage
    exact (e.injective hwz) ▸ hw
  have hJL : J = L := hxJ.symm.trans (lift_mem (z := x') rfl)
  have hKD : K ≠ D := by
    intro heq
    have hyL := lift_mem (z := y) ((hyD y hy).trans heq.symm)
    exact hdisj ⟨y, hJL.symm ▸ hyL⟩ hy
  exact (noncontact_restricted_component_maxEigenvalue_le v' e hsep' _
    J ⟨x', hxJ⟩).trans_lt (noncontact_component_subcritical_of_ne_supercritical
      v' hsep' D K hKD hD)

end Noncontact

end Erdos1084

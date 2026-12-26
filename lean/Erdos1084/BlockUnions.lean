module

public import Erdos1084.GraphBlocks
public import Erdos1084.CentralBlock

@[expose] public section

/-! Unions of subgraphs without cut vertices and acyclicity of block-cut incidence. -/

namespace Erdos1084

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem preconnected_delete {H : G.Subgraph} (hH : H.Connected)
    (hdelete : ∀ v ∈ H.verts, (H.induce (H.verts \ {v})).Preconnected) (v : V) :
    (H.induce (H.verts \ {v})).Preconnected := by
  by_cases hv : v ∈ H.verts
  · exact hdelete v hv
  · rw [Set.sdiff_singleton_eq_self hv, Subgraph.induce_self_verts]
    exact hH.preconnected

/-- Two connected subgraphs without cut vertices can be glued along two
distinct common vertices. After deleting any vertex, one remains for gluing. -/
theorem connected_no_cut_sup {H K : G.Subgraph} (hH : H.Connected) (hK : K.Connected)
    (hHdelete : ∀ v ∈ H.verts, (H.induce (H.verts \ {v})).Preconnected)
    (hKdelete : ∀ v ∈ K.verts, (K.induce (K.verts \ {v})).Preconnected)
    (hinter : (H.verts ∩ K.verts).Nontrivial) :
    (H ⊔ K).Connected ∧ ∀ v ∈ (H ⊔ K).verts, ((H ⊔ K).induce ((H ⊔ K).verts \ {v})).Preconnected := by
  obtain ⟨a, ha, b, hb, hab⟩ := hinter
  refine ⟨Subgraph.connected_sup hH.preconnected hK.preconnected ⟨a, ha⟩, ?_⟩
  intro v _
  have hsurvive : ((H.induce (H.verts \ {v}) ⊓ K.induce (K.verts \ {v}))).verts.Nonempty := by
    by_cases hav : a = v
    · exact ⟨b, ⟨hb.1, fun h => hab (hav.trans h.symm)⟩,
        ⟨hb.2, fun h => hab (hav.trans h.symm)⟩⟩
    · exact ⟨a, ⟨ha.1, hav⟩, ⟨ha.2, hav⟩⟩
  have hconn := Subgraph.connected_sup
    (preconnected_delete hH hHdelete v) (preconnected_delete hK hKdelete v) hsurvive
  refine (hconn.mono (sup_le ?_ ?_) ?_).preconnected
  · exact Subgraph.induce_mono le_sup_left (fun _ hx => ⟨Or.inl hx.1, hx.2⟩)
  · exact Subgraph.induce_mono le_sup_right (fun _ hx => ⟨Or.inr hx.1, hx.2⟩)
  · simp only [Subgraph.verts_sup, Subgraph.induce_verts, Set.union_sdiff_distrib]

/-- Distinct maximal blocks share at most one vertex. -/
theorem IsBlock.inter_verts_subsingleton {B C : G.Subgraph}
    (hB : IsBlock B) (hC : IsBlock C) (hne : B ≠ C) :
    (B.verts ∩ C.verts).Subsingleton := by
  rw [← Set.not_nontrivial_iff]
  intro hinter
  have hglue := connected_no_cut_sup hB.1.1 hC.1.1 hB.1.2 hC.1.2 hinter
  have hleB : B ⊔ C ≤ B := hB.2 hglue le_sup_left
  have hleC : B ⊔ C ≤ C := hC.2 hglue le_sup_right
  exact hne (le_antisymm (le_sup_left.trans hleC) (le_sup_right.trans hleB))

private theorem cycle_neighbors {W : Type*} {I : SimpleGraph W} {r a : W}
    {p : I.Walk r r} (hp : p.IsCycle) (ha : a ∈ p.support) :
    ∃ b ∈ p.support, ∃ c ∈ p.support, b ≠ c ∧ I.Adj a b ∧ I.Adj a c := by
  classical
  let q := p.rotate a ha
  have hq : q.IsCycle := hp.rotate ha
  refine ⟨q.snd, ?_, q.penultimate, ?_, hq.snd_ne_penultimate,
    q.adj_snd hq.not_nil, (q.adj_penultimate hq.not_nil).symm⟩
  all_goals
    apply (p.mem_support_rotate_iff a ha).mp
    exact Walk.getVert_mem_support _ _

private theorem cycle_support_delete_preconnected {W : Type*} {I : SimpleGraph W}
    {r : W} {p : I.Walk r r} (hp : p.IsCycle) (a : W) :
    (I.induce {x | x ∈ p.support ∧ x ≠ a}).Preconnected := by
  classical
  by_cases ha : a ∈ p.support
  · let q := p.rotate a ha
    have hq : q.IsCycle := hp.rotate ha
    have hn : ¬ q.tail.Nil := by
      have := hq.three_le_length
      rw [Walk.not_nil_iff_lt_length, Walk.length_tail]
      omega
    have hs : q.tail.dropLast.support ++ [a] = q.tail.support :=
      q.tail.support_dropLast_concat hn
    have hnmem : a ∉ q.tail.dropLast.support := by
      have h := hq.isPath_tail.support_nodup
      rw [← hs, List.nodup_append'] at h
      exact fun ha => h.2.2 ha (by simp)
    have hset : {x | x ∈ q.tail.dropLast.support} = {x | x ∈ p.support ∧ x ≠ a} := by
      ext x
      change x ∈ q.tail.dropLast.support ↔ x ∈ p.support ∧ x ≠ a
      have hmem : x ∈ p.support ↔ x = a ∨ x ∈ q.tail.dropLast.support := by
        rw [← p.mem_support_rotate_iff a ha]
        change x ∈ q.support ↔ _
        rw [← q.cons_support_tail hq.not_nil, ← hs]
        simp only [List.mem_cons, List.mem_append]
        tauto
      rw [hmem]
      by_cases h : x = a
      · subst x
        simp [hnmem]
      · simp [h]
    exact hset ▸ q.tail.dropLast.connected_induce_support.preconnected
  · have hset : {x | x ∈ p.support} = {x | x ∈ p.support ∧ x ≠ a} := by
      ext x
      exact ⟨fun hx => ⟨hx, fun h => ha (h ▸ hx)⟩, And.left⟩
    exact hset ▸ p.connected_induce_support.preconnected

/-- A cycle meeting a block at two distinct vertices lies entirely in the block. -/
theorem IsBlock.cycle_support_subset {B : G.Subgraph} (hB : IsBlock B)
    {r : V} {p : G.Walk r r} (hp : p.IsCycle)
    (hmeets : (B.verts ∩ {v | v ∈ p.support}).Nontrivial) :
    {v | v ∈ p.support} ⊆ B.verts := by
  let C := (⊤ : G.Subgraph).induce {v | v ∈ p.support}
  have hC : C.Connected := connected_induce_iff.mp p.connected_induce_support
  have hdelete (v : V) (_ : v ∈ C.verts) : (C.induce (C.verts \ {v})).Preconnected := by
    have heq : C.induce (C.verts \ {v}) =
        (⊤ : G.Subgraph).induce {x | x ∈ p.support ∧ x ≠ v} := by
      ext
      · simp [C]
      · simp [C]
        tauto
    rw [heq]
    exact preconnected_induce_iff.mp (cycle_support_delete_preconnected hp v)
  have hle : B ⊔ C ≤ B :=
    hB.2 (connected_no_cut_sup hB.1.1 hC hB.1.2 hdelete hmeets) le_sup_left
  exact (le_sup_right.trans hle).1

section Incidence

variable (G : SimpleGraph V)

local notation "Blocks" => {B : G.Subgraph // IsBlock B}
local notation "Cuts" => {v : V // IsCutVertex G v}

private def cycleUnion (support : Set (Blocks ⊕ Cuts)) : G.Subgraph :=
  ⨆ b : {b : Blocks // Sum.inl b ∈ support}, b.val.val

private theorem le_cycleUnion {support : List (Blocks ⊕ Cuts)} {b : Blocks}
    (hb : Sum.inl b ∈ support) : b.val ≤ cycleUnion G {x | x ∈ support} :=
  le_iSup (fun b : {b : Blocks // Sum.inl b ∈ support} => b.val.val) ⟨b, hb⟩

private theorem cycleUnion_preconnected {r : Blocks ⊕ Cuts} {p : (graphBlockCutIncidence G).Walk r r}
    (hp : p.IsCycle) (s : Set V) (hs : s = ∅ ∨ ∃ v, s = {v}) :
    let U := cycleUnion G {x | x ∈ p.support}
    (U.induce (U.verts \ s)).Preconnected := by
  classical
  let U := cycleUnion G {x | x ∈ p.support}
  let T : Set (Blocks ⊕ Cuts) := {x | x ∈ p.support ∧
    Sum.elim (fun _ => True) (fun c : Cuts => c.val ∉ s) x}
  have hT : ((graphBlockCutIncidence G).induce T).Preconnected := by
    rcases hs with h | ⟨v, h⟩
    · have hset : T = {x | x ∈ p.support} := by ext x; cases x <;> simp [T, h]
      exact hset ▸ p.connected_induce_support.preconnected
    · by_cases hv : IsCutVertex G v
      · have hset : T = {x | x ∈ p.support ∧ x ≠ Sum.inr ⟨v, hv⟩} := by
          ext x
          cases x <;> simp [T, h, Subtype.ext_iff]
        exact hset ▸ cycle_support_delete_preconnected hp (Sum.inr ⟨v, hv⟩)
      · have hset : T = {x | x ∈ p.support} := by
          ext x
          cases x with
          | inl b => simp [T]
          | inr c =>
            have hcv : c.val ≠ v := fun he => hv (he ▸ c.property)
            simp [T, h, hcv]
        exact hset ▸ p.connected_induce_support.preconnected
  let D := U.induce (U.verts \ s)
  have inside {b : Blocks} (hb : Sum.inl b ∈ p.support) :
      b.val.induce (b.val.verts \ s) ≤ D := by
    have hle := le_cycleUnion G hb
    exact Subgraph.induce_mono hle (fun _ hx => ⟨hle.1 hx.1, hx.2⟩)
  have reach {b : Blocks} (hb : Sum.inl b ∈ p.support)
      (x y : D.verts) (hx : x.val ∈ b.val.verts) (hy : y.val ∈ b.val.verts) :
      D.coe.Reachable x y := by
    have hpre : (b.val.induce (b.val.verts \ s)).Preconnected := by
      rcases hs with h | ⟨v, h⟩
      · simpa [h, Subgraph.induce_self_verts] using b.property.1.1.preconnected
      · exact h ▸ preconnected_delete b.property.1.1 b.property.1.2 v
    exact (hpre ⟨x.val, hx, x.property.2⟩ ⟨y.val, hy, y.property.2⟩).map
      (Subgraph.inclusion (inside hb))
  -- Each label has a surviving representative in the union.
  let patch : Blocks ⊕ Cuts → Set V := Sum.elim (fun b => b.val.verts) (fun c => {c.val})
  have choose_anchor (l : T) : ∃ x : D.verts, x.val ∈ patch l.val := by
    obtain ⟨a, ha, b, hb, hab, hla, hlb⟩ := cycle_neighbors hp l.property.1
    rcases l with ⟨l, hl⟩
    cases l with
    | inl B =>
      cases a with
      | inl A => exact False.elim hla
      | inr c =>
        cases b with
        | inl A => exact False.elim hlb
        | inr d =>
          have hB := (le_cycleUnion G hl.1).1
          rcases hs with h | ⟨v, h⟩
          · exact ⟨⟨c.val, hB hla, by simp [h]⟩, hla⟩
          · by_cases hc : c.val = v
            · have hd : d.val ≠ v := fun hd => hab (congrArg Sum.inr
                (Subtype.ext (hc.trans hd.symm)))
              exact ⟨⟨d.val, hB hlb, by simpa [h] using hd⟩, hlb⟩
            · exact ⟨⟨c.val, hB hla, by simpa [h] using hc⟩, hla⟩
    | inr c =>
      cases a with
      | inl B => exact ⟨⟨c.val, (le_cycleUnion G ha).1 hla, hl.2⟩, rfl⟩
      | inr d => exact False.elim hla
  choose anchor hanchor using choose_anchor
  have hedge (a b : T) (hab : ((graphBlockCutIncidence G).induce T).Adj a b) :
      D.coe.Reachable (anchor a) (anchor b) := by
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    cases a with
    | inl A =>
      cases b with
      | inl B => exact False.elim hab
      | inr c =>
        have hc : (anchor ⟨Sum.inr c, hb⟩).val = c.val := hanchor ⟨Sum.inr c, hb⟩
        exact reach ha.1 _ _ (hanchor ⟨Sum.inl A, ha⟩) (hc.symm ▸ hab)
    | inr c =>
      cases b with
      | inl B =>
        have hc : (anchor ⟨Sum.inr c, ha⟩).val = c.val := hanchor ⟨Sum.inr c, ha⟩
        exact reach hb.1 _ _ (hc.symm ▸ hab) (hanchor ⟨Sum.inl B, hb⟩)
      | inr d => exact False.elim hab
  -- Lift the surviving incidence walk to reachability inside the union.
  have hchain (a b : T) : D.coe.Reachable (anchor a) (anchor b) := by
    obtain ⟨w⟩ := hT a b
    induction w with
    | nil => exact Reachable.rfl
    | cons hstep _ ih => exact (hedge _ _ hstep).trans ih
  have touch (x : D.verts) : ∃ l : T, D.coe.Reachable x (anchor l) := by
    have hx : x.val ∈ U.verts := x.property.1
    obtain ⟨⟨b, hb⟩, hx⟩ := Set.mem_iUnion.mp (Subgraph.verts_iSup ▸ hx)
    let l : T := ⟨Sum.inl b, hb, trivial⟩
    exact ⟨l, reach hb _ _ hx (hanchor l)⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, ha⟩ := touch x
  obtain ⟨b, hb⟩ := touch y
  exact ha.trans ((hchain a b).trans hb.symm)

/-- The incidence graph of maximal blocks and cut vertices is acyclic.
A cycle would give a connected union that survives every vertex deletion,
forcing all its blocks to coincide by maximality. -/
theorem graphBlockCutIncidence_isAcyclic : (graphBlockCutIncidence G).IsAcyclic := by
  intro r p hp
  have twoBlocks : ∃ B C : Blocks, Sum.inl B ∈ p.support ∧
      Sum.inl C ∈ p.support ∧ B ≠ C := by
    have rightOnCycle : ∃ c : Cuts, Sum.inr c ∈ p.support := by
      cases r with
      | inr c => exact ⟨c, p.start_mem_support⟩
      | inl B =>
        obtain ⟨a, ha, b, hb, hab, hBa, hBb⟩ := cycle_neighbors hp p.start_mem_support
        cases a with
        | inl A => exact False.elim hBa
        | inr c => exact ⟨c, ha⟩
    obtain ⟨c, hc⟩ := rightOnCycle
    obtain ⟨a, ha, b, hb, hab, hca, hcb⟩ := cycle_neighbors hp hc
    cases a with
    | inr d => exact False.elim hca
    | inl B =>
      cases b with
      | inr d => exact False.elim hcb
      | inl C => exact ⟨B, C, ha, hb, fun h => hab (congrArg Sum.inl h)⟩
  obtain ⟨B, C, hB, hC, hne⟩ := twoBlocks
  let U := cycleUnion G {x | x ∈ p.support}
  have hBU : B.val ≤ U := le_cycleUnion G hB
  have hCU : C.val ≤ U := le_cycleUnion G hC
  have hconn : U.Connected := by
    refine Subgraph.connected_iff.mpr ⟨?_, B.property.1.1.nonempty.mono hBU.1⟩
    simpa [U, Subgraph.induce_self_verts] using cycleUnion_preconnected G hp ∅ (Or.inl rfl)
  have hdelete (v : V) (_ : v ∈ U.verts) : (U.induce (U.verts \ {v})).Preconnected :=
    cycleUnion_preconnected G hp {v} (Or.inr ⟨v, rfl⟩)
  have hUB := B.property.2 ⟨hconn, hdelete⟩ hBU
  have hUC := C.property.2 ⟨hconn, hdelete⟩ hCU
  exact hne (Subtype.ext (le_antisymm (hBU.trans hUC) (hCU.trans hUB)))

end Incidence

end Erdos1084

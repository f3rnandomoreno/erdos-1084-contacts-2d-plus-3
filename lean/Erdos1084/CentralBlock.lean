module

public import Erdos1084.CountingEdges
public import Erdos1084.GraphBlocks
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-! The finite incidence argument for existence in the central-block lemma. -/
namespace Erdos1084

/-- Choosing one neighbour at each vertex of a nonempty finite acyclic graph forces
some edge to be chosen at both endpoints. Otherwise the choices inject the vertices
into the edge set, which has strictly smaller cardinality. -/
theorem exists_mutual_neighbor_of_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (next : V → V)
    (hnext : ∀ v, G.Adj v (next v)) :
    ∃ v, next (next v) = v := by
  by_contra! h
  let edge (v : V) : G.edgeSet := ⟨s(v, next v), hnext v⟩
  have hinj : Function.Injective edge := by
    intro v w he
    have he' : s(v, next v) = s(w, next w) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨hvw, _⟩ | ⟨hvw, hwv⟩
    · exact hvw
    · exact (h v (by rw [hwv, ← hvw])).elim
  have hcard := Nat.card_le_card_of_injective edge hinj
  change Nat.card V ≤ G.edgeSet.ncard at hcard
  have hlt := hG.ncard_edgeSet_add_one_le_card
  omega

/-- The bipartite graph on block labels and cut-vertex labels, with membership
as incidence. -/
def blockCutIncidence {B C V : Type*} (blocks : B → Set V) (cut : C → V) :
    SimpleGraph (B ⊕ C) where
  Adj x y := match x, y with
    | .inl b, .inr c | .inr c, .inl b => cut c ∈ blocks b
    | _, _ => False
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> exact id
  loopless := by constructor; intro x; cases x <;> exact id

/-- If each cut vertex has a preferred incident block, some block is preferred
at all of its incident cut vertices. Connectedness is unnecessary. -/
theorem exists_block_preferred_at_every_cut {B C V : Type*} [Finite B] [Finite C]
    [Nonempty B] (blocks : B → Set V) (cut : C → V)
    (hG : (blockCutIncidence blocks cut).IsAcyclic)
    (preferred : C → B) (hpreferred : ∀ c, cut c ∈ blocks (preferred c)) :
    ∃ b, ∀ c, cut c ∈ blocks b → preferred c = b := by
  classical
  by_contra! h
  choose bad hinc hbad using h
  let next : B ⊕ C → B ⊕ C := Sum.elim (Sum.inr ∘ bad) (Sum.inl ∘ preferred)
  have hnext (x : B ⊕ C) : (blockCutIncidence blocks cut).Adj x (next x) := by
    cases x with
    | inl b => exact hinc b
    | inr c => exact hpreferred c
  obtain ⟨x, hx⟩ := exists_mutual_neighbor_of_isAcyclic _ hG next hnext
  cases x with
  | inl b => exact hbad b (Sum.inl.inj hx)
  | inr c =>
    have hc : bad (preferred c) = c := Sum.inr.inj hx
    exact hbad (preferred c) (congrArg preferred hc)

/-- A deletion component determines a preferred incident block whenever such a
block meets it away from the deleted vertex. If each incident block minus that
vertex lies in a single deletion component, meeting the chosen component implies
containment. These two incidence properties suffice for centrality. -/
theorem exists_central_block_of_incidence {B C V : Type*} [Finite B] [Finite C]
    [Nonempty B] (blocks : B → Set V) (cut : C → V) (D : C → Set V)
    (hG : (blockCutIncidence blocks cut).IsAcyclic)
    (hmeets : ∀ c, ∃ b, cut c ∈ blocks b ∧ ((blocks b \ {cut c}) ∩ D c).Nonempty)
    (hcontained : ∀ b c, cut c ∈ blocks b → ((blocks b \ {cut c}) ∩ D c).Nonempty →
      blocks b \ {cut c} ⊆ D c) :
    ∃ b, ∀ c, cut c ∈ blocks b → blocks b \ {cut c} ⊆ D c := by
  classical
  choose preferred hinc hinter using hmeets
  obtain ⟨b, hb⟩ := exists_block_preferred_at_every_cut blocks cut hG preferred hinc
  refine ⟨b, ?_⟩
  intro c hc
  exact hcontained b c hc (hb c hc ▸ hinter c)

/-- Conditional graph form of central-block existence. Incident edges are covered
by the supplied blocks, and deleting an incident cut vertex leaves the vertices
of each block mutually reachable in the deleted graph. The selected components
can be arbitrary components of the respective deletions. -/
theorem exists_central_block_of_deleted_components {B C V : Type*}
    [Finite B] [Finite C] [Nonempty B] [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (blocks : B → Set V) (cut : C → V) (hG : (blockCutIncidence blocks cut).IsAcyclic)
    (hcover : ∀ c q, G.Adj (cut c) q → ∃ b, cut c ∈ blocks b ∧ q ∈ blocks b)
    (hreach : ∀ b c, cut c ∈ blocks b → ∀ x y : {x : V // x ≠ cut c},
      x.val ∈ blocks b → y.val ∈ blocks b → (G.induce {x | x ≠ cut c}).Reachable x y)
    (D : ∀ c, (G.induce {x | x ≠ cut c}).ConnectedComponent) :
    ∃ b, ∀ c, cut c ∈ blocks b → ∀ x : {x : V // x ≠ cut c}, x.val ∈ blocks b →
      (G.induce {x | x ≠ cut c}).connectedComponentMk x = D c := by
  let support (c : C) : Set V := {x | ∃ p : D c, p.val.val = x}
  have hmeets (c : C) : ∃ b, cut c ∈ blocks b ∧ ((blocks b \ {cut c}) ∩ support c).Nonempty := by
    obtain ⟨p⟩ := (D c).connected_toSimpleGraph.nonempty
    obtain ⟨q, y, hy, hadj⟩ := induced_component_adj_compl G {x | x ≠ cut c} (D c) p
      (r := cut c) (by simp) (hconn.preconnected _ _)
    have heq : y = cut c := by simpa using hy
    rw [heq] at hadj
    obtain ⟨b, hb, hq⟩ := hcover c q.val.val hadj
    exact ⟨b, hb, q.val.val, ⟨hq, q.val.property⟩, q, rfl⟩
  have hcontained (b : B) (c : C) (hc : cut c ∈ blocks b)
      (hmeet : ((blocks b \ {cut c}) ∩ support c).Nonempty) : blocks b \ {cut c} ⊆ support c := by
    obtain ⟨y, ⟨hy, _⟩, q, rfl⟩ := hmeet
    intro x hx
    let x' : {x : V // x ≠ cut c} := ⟨x, hx.2⟩
    have hxy := SimpleGraph.ConnectedComponent.sound (hreach b c hc x' q.val hx.1 hy)
    exact ⟨⟨x', hxy.trans q.property⟩, rfl⟩
  obtain ⟨b, hb⟩ := exists_central_block_of_incidence blocks cut support hG hmeets hcontained
  refine ⟨b, ?_⟩
  intro c hc x hx
  obtain ⟨p, hp⟩ := hb c hc (show x.val ∈ blocks b \ {cut c} from ⟨hx, x.property⟩)
  have heq : p.val = x := Subtype.ext hp
  exact heq ▸ p.property

/-- The incidence graph of the maximal blocks and cut vertices of `G`. -/
def graphBlockCutIncidence {V : Type*} (G : SimpleGraph V) :
    SimpleGraph ({B : G.Subgraph // IsBlock B} ⊕ {v : V // IsCutVertex G v}) :=
  blockCutIncidence (fun B => B.val.verts) Subtype.val

/-- For the actual maximal blocks, acyclicity of the block-cut incidence graph
is enough to apply the central-block argument to any selection of deletion components. -/
theorem exists_central_block_of_isAcyclic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hacyclic : (graphBlockCutIncidence G).IsAcyclic)
    (D : ∀ c : {v : V // IsCutVertex G v}, (G.induce {x | x ≠ c.val}).ConnectedComponent) :
    ∃ B : G.Subgraph, IsBlock B ∧ ∀ c : {v : V // IsCutVertex G v}, c.val ∈ B.verts →
      ∀ x : {x : V // x ≠ c.val}, x.val ∈ B.verts →
        (G.induce {x | x ≠ c.val}).connectedComponentMk x = D c := by
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨B, hB, _⟩ := exists_block_containing_vertex (G := G) v
  let : Nonempty {B : G.Subgraph // IsBlock B} := ⟨⟨B, hB⟩⟩
  obtain ⟨K, hK⟩ := exists_central_block_of_deleted_components G hconn
    (fun B : {B : G.Subgraph // IsBlock B} => B.val.verts) Subtype.val hacyclic
    (by
      intro c q hcq
      obtain ⟨K, hK, hadj⟩ := exists_block_containing_edge hcq
      exact ⟨⟨K, hK⟩, hadj.fst_mem, hadj.snd_mem⟩)
    (fun K _ hc x y hx hy => K.property.reachable_after_delete hc x y hx hy) D
  exact ⟨K.val, K.property, hK⟩

section Noncontact

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The manuscript's robustness condition on `Q`, indexed by `α`: deleting
any vertex of its supercritical component leaves a supercritical component. -/
def NoncontactRobust (v : α → E) (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent) : Prop :=
  ∀ s : S,
    letI : Fintype {p : α // p ≠ s.val} := Fintype.ofFinite _
    let u : {p : α // p ≠ s.val} ↪ α := Function.Embedding.subtype _
    let hsep' : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ u) p - (v ∘ u) q‖ :=
      fun p q hpq => hsep (u p) (u q) (fun h => hpq (u.injective h))
    ∃ D, 1 < (noncontactComponentMaxEigenvalue (v ∘ u) hsep' D).val

/-- For a robust configuration, the survivor of each deletion is unique,
lies in the original supercritical component away from the deleted point,
and every other component after the deletion is strictly subcritical. -/
theorem noncontact_robust_survivors (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val)
    (hrob : NoncontactRobust v hsep S) (s : S) :
    letI : Fintype {p : α // p ≠ s.val} := Fintype.ofFinite _
    let u : {p : α // p ≠ s.val} ↪ α := Function.Embedding.subtype _
    let hsep' : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ u) p - (v ∘ u) q‖ :=
      fun p q hpq => hsep (u p) (u q) (fun h => hpq (u.injective h))
    ∃ D : (noncontactGraph (v ∘ u)).ConnectedComponent,
      1 < (noncontactComponentMaxEigenvalue (v ∘ u) hsep' D).val ∧
      (∀ p : D, (noncontactGraph v).connectedComponentMk (u p.val) = S) ∧
      (∀ K, K ≠ D → (noncontactComponentMaxEigenvalue (v ∘ u) hsep' K).val < 1) := by
  dsimp only [NoncontactRobust] at hrob
  intro u hsep'
  let : Fintype {p : α // p ≠ s.val} := Fintype.ofFinite _
  obtain ⟨D, hD⟩ := hrob s
  refine ⟨D, hD, ?_, ?_⟩
  · intro p
    by_contra hp
    have hle := noncontact_restricted_component_maxEigenvalue_le v u hsep hsep' D p
    have hlt := noncontact_component_subcritical_of_ne_supercritical v hsep S _ hp hsuper
    exact (not_lt_of_ge hle) (lt_trans hlt hD)
  · intro K hK
    exact noncontact_component_subcritical_of_ne_supercritical (v ∘ u) hsep' D K hK hD

end Noncontact

end Erdos1084

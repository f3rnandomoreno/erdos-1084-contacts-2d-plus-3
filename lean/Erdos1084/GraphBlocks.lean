module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-! Maximal connected subgraphs without cut vertices. -/

namespace Erdos1084

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex of a connected graph is a cut vertex when its deletion leaves
two vertices that cannot reach each other. -/
def IsCutVertex (G : SimpleGraph V) (v : V) : Prop :=
  ¬ (G.induce {x | x ≠ v}).Preconnected

/-- In a connected subgraph, a vertex is a cut vertex if deleting it leaves
two remaining vertices that cannot reach each other. Using preconnectedness
in the deletion condition includes one-vertex blocks. -/
def IsBlock (B : G.Subgraph) : Prop :=
  Maximal (fun H : G.Subgraph => H.Connected ∧
    ∀ v ∈ H.verts, (H.induce (H.verts \ {v})).Preconnected) B

/-- In a finite graph, any connected subgraph without cut vertices lies in a block. -/
theorem exists_isBlock_ge [Finite V] {H : G.Subgraph} (hconn : H.Connected)
    (hdelete : ∀ v ∈ H.verts, (H.induce (H.verts \ {v})).Preconnected) :
    ∃ B : G.Subgraph, IsBlock B ∧ H ≤ B := by
  let candidates : Set G.Subgraph := {B | H ≤ B ∧ B.Connected ∧
    ∀ v ∈ B.verts, (B.induce (B.verts \ {v})).Preconnected}
  obtain ⟨B, hB⟩ := (Set.toFinite candidates).exists_maximal
    ⟨H, le_rfl, hconn, hdelete⟩
  exact ⟨B, ⟨hB.1.2, fun K hK hBK => hB.2 ⟨hB.1.1.trans hBK, hK⟩ hBK⟩, hB.1.1⟩

/-- Every vertex of a finite graph belongs to a block, including isolated vertices. -/
theorem exists_block_containing_vertex [Finite V] (v : V) :
    ∃ B : G.Subgraph, IsBlock B ∧ v ∈ B.verts := by
  obtain ⟨B, hB, hle⟩ := exists_isBlock_ge (G := G)
    (H := G.singletonSubgraph v) SimpleGraph.Subgraph.singletonSubgraph_connected (by
      intro w hw
      have hwv : w = v := by simpa using hw
      subst w
      refine ⟨fun x _ => ?_⟩
      have hx : x.val ∈ ({v} : Set V) \ {v} := x.property
      exact (hx.2 hx.1).elim)
  exact ⟨B, hB, (SimpleGraph.singletonSubgraph_le_iff v B).mp hle⟩

/-- Every edge of a finite graph is an edge of some block. -/
theorem exists_block_containing_edge [Finite V] {u v : V} (huv : G.Adj u v) :
    ∃ B : G.Subgraph, IsBlock B ∧ B.Adj u v := by
  obtain ⟨B, hB, hle⟩ := exists_isBlock_ge (G := G)
    (H := G.subgraphOfAdj huv) (SimpleGraph.Subgraph.subgraphOfAdj_connected huv) (by
      intro w hw
      have hw' : w = u ∨ w = v := by simpa using hw
      refine ⟨fun x y => ?_⟩
      have remaining (z : ((G.subgraphOfAdj huv).verts \ {w} : Set V)) :
          z.val = u ∨ z.val = v := by
        have hz : z.val ∈ (G.subgraphOfAdj huv).verts := z.property.1
        simpa using hz
      have avoid (z : ((G.subgraphOfAdj huv).verts \ {w} : Set V)) : z.val ≠ w :=
        z.property.2
      have hxy : x = y := Subtype.ext (by
        rcases hw' with rfl | rfl
        · exact ((remaining x).resolve_left (avoid x)).trans
            ((remaining y).resolve_left (avoid y)).symm
        · exact ((remaining x).resolve_right (avoid x)).trans
            ((remaining y).resolve_right (avoid y)).symm)
      exact hxy ▸ SimpleGraph.Reachable.rfl)
  exact ⟨B, hB, (SimpleGraph.subgraphOfAdj_le_iff huv B).mp hle⟩

/-- Vertices of a block remain mutually reachable in the ambient graph after
deleting a vertex of the block. The walk can be taken inside the block. -/
theorem IsBlock.reachable_after_delete {B : G.Subgraph} (hB : IsBlock B)
    {v : V} (hv : v ∈ B.verts) (x y : {x : V // x ≠ v})
    (hx : x.val ∈ B.verts) (hy : y.val ∈ B.verts) :
    (G.induce {x | x ≠ v}).Reachable x y := by
  rw [G.induce_eq_coe_induce_top]
  have hle : B.induce (B.verts \ {v}) ≤ (⊤ : G.Subgraph).induce {x | x ≠ v} :=
    SimpleGraph.Subgraph.induce_mono le_top (fun _ hz => hz.2)
  exact (hB.1.2 v hv ⟨x.val, hx, x.property⟩ ⟨y.val, hy, y.property⟩).map
    (SimpleGraph.Subgraph.inclusion hle)

end Erdos1084

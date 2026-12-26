module

public import Erdos1084.BlockUnions

@[expose] public section

/-! The survivor of a robust deletion and central-block existence for the noncontact graph. -/

namespace Erdos1084

open SimpleGraph

/-- Deleting a vertex from a connected component gives an induced subgraph of
the deletion in the original graph. -/
def componentDeletionEmbedding {V : Type*} {G : SimpleGraph V}
    (S : G.ConnectedComponent) (s : S) :
    S.toSimpleGraph.induce {x | x ≠ s} ↪g G.induce {x | x ≠ s.val} where
  toFun x := ⟨x.val.val, fun h => x.property (Subtype.ext h)⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun p : {p : V // p ≠ s.val} => p.val) h
  map_rel_iff' := Iff.rfl

/-- An ambient deletion component contained in the original component is
exactly a component of the deletion restricted to that original component. -/
theorem exists_component_of_componentDeletion {V : Type*} {G : SimpleGraph V}
    (S : G.ConnectedComponent) (s : S)
    (D : (G.induce {x | x ≠ s.val}).ConnectedComponent)
    (hD : ∀ p : D, G.connectedComponentMk p.val.val = S) :
    ∃ C : (S.toSimpleGraph.induce {x | x ≠ s}).ConnectedComponent,
      componentDeletionEmbedding S s '' C.supp = D.supp := by
  let G' := S.toSimpleGraph.induce {x | x ≠ s}
  let e := componentDeletionEmbedding S s
  let lift : D.toSimpleGraph →g G' :=
    { toFun := fun p => ⟨⟨p.val.val, hD p⟩, fun h => p.val.property (congrArg Subtype.val h)⟩
      map_rel' := id }
  obtain ⟨p⟩ := D.connected_toSimpleGraph.nonempty
  refine ⟨G'.connectedComponentMk (lift p), Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hx)
    exact (ConnectedComponent.sound (h.map e.toHom)).trans p.property
  · intro x hx
    let q : D := ⟨x, hx⟩
    exact ⟨lift q, ConnectedComponent.sound ((D.connected_toSimpleGraph.preconnected q p).map lift),
      Subtype.ext rfl⟩

section Noncontact

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The supercritical survivor of a robust deletion has exactly the support of
a component of the deletion of the original supercritical component. -/
theorem noncontact_robust_survivors_in_component (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val)
    (hrob : NoncontactRobust v hsep S) (s : S) :
    letI : Fintype {p : α // p ≠ s.val} := Fintype.ofFinite _
    let u : {p : α // p ≠ s.val} ↪ α := Function.Embedding.subtype _
    let hsep' : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ u) p - (v ∘ u) q‖ :=
      fun p q hpq => hsep (u p) (u q) (fun h => hpq (u.injective h))
    ∃ (D : (noncontactGraph (v ∘ u)).ConnectedComponent)
      (C : (S.toSimpleGraph.induce {x | x ≠ s}).ConnectedComponent),
      1 < (noncontactComponentMaxEigenvalue (v ∘ u) hsep' D).val ∧
      componentDeletionEmbedding S s '' C.supp = D.supp := by
  intro u hsep'
  let : Fintype {p : α // p ≠ s.val} := Fintype.ofFinite _
  obtain ⟨D, hD, hinside, _⟩ := noncontact_robust_survivors v hsep S hsuper hrob s
  obtain ⟨C, hC⟩ := exists_component_of_componentDeletion S s D hinside
  exact ⟨D, C, hD, hC⟩

/-- Existence in the manuscript's central-block lemma. At each cut vertex of
the block, every remaining vertex of the block belongs to the supercritical
survivor of that deletion. -/
theorem exists_noncontact_central_block (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val)
    (hrob : NoncontactRobust v hsep S) :
    ∃ B : S.toSimpleGraph.Subgraph, IsBlock B ∧
      ∀ c : {s : S // IsCutVertex S.toSimpleGraph s}, c.val ∈ B.verts →
        letI : Fintype {p : α // p ≠ c.val.val} := Fintype.ofFinite _
        let u : {p : α // p ≠ c.val.val} ↪ α := Function.Embedding.subtype _
        let hsep' : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ u) p - (v ∘ u) q‖ :=
          fun p q hpq => hsep (u p) (u q) (fun h => hpq (u.injective h))
        ∃ D : (noncontactGraph (v ∘ u)).ConnectedComponent,
          1 < (noncontactComponentMaxEigenvalue (v ∘ u) hsep' D).val ∧
          ∀ x : {x : S // x ≠ c.val}, x.val ∈ B.verts →
            (noncontactGraph (v ∘ u)).connectedComponentMk
              (componentDeletionEmbedding S c.val x) = D := by
  let : Fintype S := Fintype.ofFinite _
  choose D C hD hC using fun s => noncontact_robust_survivors_in_component v hsep S hsuper hrob s
  obtain ⟨B, hB, hcentral⟩ := exists_central_block_of_isAcyclic S.toSimpleGraph
    S.connected_toSimpleGraph (graphBlockCutIncidence_isAcyclic _) (fun c => C c.val)
  refine ⟨B, hB, fun c hc => ⟨D c.val, hD c.val, fun x hx => ?_⟩⟩
  have hmem : x ∈ (C c.val).supp := hcentral c hc x hx
  have himage := Set.mem_image_of_mem (componentDeletionEmbedding S c.val) hmem
  rw [hC c.val] at himage
  exact himage

end Noncontact

end Erdos1084

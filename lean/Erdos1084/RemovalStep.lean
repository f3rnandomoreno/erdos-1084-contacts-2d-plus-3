module

public import Erdos1084.BlockExcess
public import Erdos1084.CentralBlockNullity

@[expose] public section

namespace Erdos1084

open SimpleGraph

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The initial excess and size bounds follow from the total edge bound
and the cardinality of the supercritical component. -/
theorem blockExcess_initial {G : SimpleGraph α} {S : G.ConnectedComponent}
    {B : S.toSimpleGraph.Subgraph} (hB : IsBlock B) {d w : ℕ}
    (hsize : (S.supp.ncard : ℤ) = 2*(d : ℤ)+3-w)
    (hedges : (S.toSimpleGraph.edgeSet.ncard : ℤ) ≤ 4*(d : ℤ)+2) :
    blockExcess B ≤ 2*(d : ℤ)+w-1 ∧ (B.verts.ncard : ℤ) ≤ 2*(d : ℤ)+3-w := by
  have hc : (⊤ : S.toSimpleGraph.Subgraph).Connected :=
    ⟨S.connected_toSimpleGraph.map ⟨fun x => ⟨x, Set.mem_univ _⟩, fun h => h⟩
      (fun x => ⟨x.val, Subtype.ext rfl⟩)⟩
  have he := blockExcess_mono hB.1.1 hc le_top
  unfold blockExcess at he
  rw [Subgraph.edgeSet_top, Subgraph.verts_top, Set.ncard_univ] at he
  have hv := Set.ncard_le_ncard (Set.subset_univ B.verts)
  rw [Set.ncard_univ] at hv
  change _ ≤ (S.toSimpleGraph.edgeSet.ncard : ℤ) - (S.supp.ncard : ℤ) at he
  change B.verts.ncard ≤ S.supp.ncard at hv
  unfold blockExcess
  omega

/-- If the configuration remains robust after deleting a maximum-degree
vertex, every central block of the survivor obeys the next recurrence bounds. -/
theorem noncontact_central_block_recurrence_step (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hS : 1 < (noncontactComponentMaxEigenvalue v hv S).val)
    (hrob : NoncontactRobust v hv S) {B : S.toSimpleGraph.Subgraph}
    (hB : IsBlock B) (hcentral : NoncontactCentral v hv S B)
    {c b : ℤ} (hc : 0 ≤ blockExcess B) (hcb : blockExcess B ≤ c)
    (hbb : (B.verts.ncard : ℤ) ≤ b) :
    ∃ s : B.verts, (∀ x : B.verts, (B.coe.neighborSet x).ncard ≤
        (B.coe.neighborSet s).ncard) ∧
      letI : Fintype {p : α // p ≠ s.val.val} := Fintype.ofFinite _
      let e : {p : α // p ≠ s.val.val} ↪ α := Function.Embedding.subtype _
      let hw : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖ :=
        fun p q hpq => hv (e p) (e q) (fun h => hpq (e.injective h))
      ∀ (T : (noncontactGraph (v ∘ e)).ConnectedComponent),
        1 < (noncontactComponentMaxEigenvalue (v ∘ e) hw T).val →
        NoncontactRobust (v ∘ e) hw T →
        ∀ {A : T.toSimpleGraph.Subgraph}, IsBlock A →
          NoncontactCentral (v ∘ e) hw T A →
          blockExcess A ≤ c-1-(2*c+b-1)/b ∧ (A.verts.ncard : ℤ) ≤ b-1 := by
  classical
  obtain ⟨s, hmax, hconn, hstep⟩ := hB.exists_recurrence_delete hc hcb hbb
  refine ⟨s, hmax, ?_⟩
  intro e hw T hT hrobT A hA hcentralT
  let D := B.deleteVerts {s.val}
  have hnest (x : A.verts) :=
    noncontact_central_block_nesting v hv S hS hrob hB hcentral s.val s.property
      T hT hrobT hA hcentralT x.val x.property
  choose z hz hzB hzs using hnest
  let f : A.coe →g D.coe :=
    ⟨fun x => ⟨z x, hzB x, hzs x⟩, fun {x y} h => by
      have ha : S.toSimpleGraph.Adj (z x) (z y) := by
        change (noncontactGraph v).Adj (z x).val (z y).val
        rw [hz x, hz y]
        exact (show A.Adj x.val y.val from h).adj_sub
      exact ⟨⟨hzB x, hzs x⟩, ⟨hzB y, hzs y⟩, hB.isInduced (hzB x) (hzB y) ha⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply e.injective
    rw [← hz x, ← hz y]
    exact congrArg (fun t : D.verts => t.val.val) h
  obtain ⟨he, hn⟩ := blockExcess_le_of_embedding hA.1.1 hconn f hf
  obtain ⟨he', hn'⟩ := hstep hconn (le_refl D)
  exact ⟨he.trans he', (by exact_mod_cast hn : (A.verts.ncard : ℤ) ≤ D.verts.ncard).trans hn'⟩

end Erdos1084

module

public import Erdos1084.CentralBlockSeparation

@[expose] public section

/-! Induced components and subcriticality in central-block nesting. -/

namespace Erdos1084

open SimpleGraph

/-- Deletion inside a component preserves and reflects membership in the same
connected component of the deletion. -/
theorem componentDeletionEmbedding_componentMk_eq_iff
    {V : Type*} {G : SimpleGraph V} (S : G.ConnectedComponent) (s : S)
    (x y : {z : S // z ≠ s}) :
    (G.induce {z | z ≠ s.val}).connectedComponentMk (componentDeletionEmbedding S s x) =
      (G.induce {z | z ≠ s.val}).connectedComponentMk (componentDeletionEmbedding S s y) ↔
    (S.toSimpleGraph.induce {z | z ≠ s}).connectedComponentMk x =
      (S.toSimpleGraph.induce {z | z ≠ s}).connectedComponentMk y := by
  let e := componentDeletionEmbedding S s
  constructor
  · intro h
    let D := (G.induce {z | z ≠ s.val}).connectedComponentMk (e y)
    have hinside (p : D) : G.connectedComponentMk p.val.val = S := by
      let f : G.induce {z | z ≠ s.val} →g G := ⟨Subtype.val, id⟩
      exact (ConnectedComponent.sound ((ConnectedComponent.exact p.property).map f)).trans
        y.val.property
    obtain ⟨C, hC⟩ := exists_component_of_componentDeletion S s D hinside
    have lift {z : {z : S // z ≠ s}} (hz : e z ∈ D.supp) : z ∈ C.supp := by
      rw [← hC] at hz
      obtain ⟨w, hw, hwz⟩ := hz
      exact e.injective hwz ▸ hw
    exact (lift h).trans (lift rfl).symm
  · intro h
    exact ConnectedComponent.sound ((ConnectedComponent.exact h).map e.toHom)

section Noncontact

variable {α β E : Type*} [Fintype α] [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point-preserving embedding between noncontact component supports cannot
increase the maximal eigenvalue on the smaller support. The ambient
configurations may have different index types. -/
theorem noncontact_component_maxEigenvalue_le_of_embedding (v : α → E) (w : β → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hw : ∀ p q, p ≠ q → 1 ≤ ‖w p - w q‖)
    (J : (noncontactGraph v).ConnectedComponent) (K : (noncontactGraph w).ConnectedComponent)
    (e : K ↪ J) (he : ∀ p : K, v (e p) = w p) :
    (noncontactComponentMaxEigenvalue w hw K).val ≤
      (noncontactComponentMaxEigenvalue v hv J).val := by
  let : Fintype J := Fintype.ofFinite J
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨x, hx, hxe, _⟩ := (noncontactComponentMaxEigenvalue w hw K).property
  obtain ⟨_, _, _, hbound⟩ := (noncontactComponentMaxEigenvalue v hv J).property
  obtain ⟨p⟩ := K.connected_toSimpleGraph.nonempty
  have hpoints : (fun q : J => v q) ∘ e = fun q : K => w q := funext he
  exact noncontact_eigenvalue_le_rayleigh_of_embedding (fun q : J => v q) e
    x ⟨p, (hx p).ne'⟩ _ _ (hpoints.symm ▸ hxe) hbound

/-- A connected restriction of the original configuration that lies in
`S`, avoids `s`, and meets a subcritical component of `S - s` is subcritical. -/
theorem noncontact_component_subcritical_of_meets_componentDeletion (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) (e : β ↪ α)
    (hw : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖)
    (S : (noncontactGraph v).ConnectedComponent) (s : S)
    (K : (noncontactGraph (v ∘ e)).ConnectedComponent)
    (hinside : ∀ p : K, (noncontactGraph v).connectedComponentMk (e p.val) = S)
    (havoid : ∀ p : K, e p.val ≠ s.val)
    (J : (S.toSimpleGraph.induce {z | z ≠ s}).ConnectedComponent) (p : K)
    (hp : (S.toSimpleGraph.induce {z | z ≠ s}).connectedComponentMk
      ⟨⟨e p.val, hinside p⟩, fun h => havoid p (congrArg Subtype.val h)⟩ = J) :
    letI : Fintype {z : S // z ≠ s} := Fintype.ofFinite _
    let u : {z : S // z ≠ s} ↪ α := (componentDeletionEmbedding S s).toEmbedding.trans
      (Function.Embedding.subtype _)
    let hu : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ u) p - (v ∘ u) q‖ :=
      fun p q hpq => hv (u p) (u q) (fun h => hpq (u.injective h))
    (noncontactComponentMaxEigenvalue (v ∘ u) hu J).val < 1 →
      (noncontactComponentMaxEigenvalue (v ∘ e) hw K).val < 1 := by
  intro u hu hJ
  let : Fintype {z : S // z ≠ s} := Fintype.ofFinite _
  let f : K.toSimpleGraph →g S.toSimpleGraph.induce {z | z ≠ s} :=
    ⟨fun q => ⟨⟨e q.val, hinside q⟩, fun h => havoid q (congrArg Subtype.val h)⟩, id⟩
  let g : K ↪ J :=
    ⟨fun q => ⟨f q, (ConnectedComponent.sound
      ((K.connected_toSimpleGraph.preconnected q p).map f)).trans hp⟩,
      fun a b h => Subtype.ext (e.injective
        (congrArg (fun q : J => q.val.val.val) h))⟩
  exact (noncontact_component_maxEigenvalue_le_of_embedding (v ∘ u) (v ∘ e)
    hu hw J K g (fun _ => rfl)).trans_lt hJ

/-- Centrality means that the surviving part of the block belongs to the
supercritical component after deleting any of its ambient cut vertices. -/
def NoncontactCentral (v : α → E) (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent) (B : S.toSimpleGraph.Subgraph) : Prop :=
  ∀ c : {s : S // IsCutVertex S.toSimpleGraph s}, c.val ∈ B.verts →
    letI : Fintype {p : α // p ≠ c.val.val} := Fintype.ofFinite _
    let u : {p : α // p ≠ c.val.val} ↪ α := Function.Embedding.subtype _
    let hu : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ u) p - (v ∘ u) q‖ :=
      fun p q hpq => hv (u p) (u q) (fun h => hpq (u.injective h))
    ∃ D : (noncontactGraph (v ∘ u)).ConnectedComponent,
      1 < (noncontactComponentMaxEigenvalue (v ∘ u) hu D).val ∧
      ∀ x : {x : S // x ≠ c.val}, x.val ∈ B.verts →
        (noncontactGraph (v ∘ u)).connectedComponentMk
          (componentDeletionEmbedding S c.val x) = D

/-- Lemma 9 (nesting). After deleting a vertex of a central block, the
central block of the robust survivor lies in the original block minus that vertex. -/
theorem noncontact_central_block_nesting (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hS : 1 < (noncontactComponentMaxEigenvalue v hv S).val)
    (hrob : NoncontactRobust v hv S) {B : S.toSimpleGraph.Subgraph}
    (hB : IsBlock B) (hcentral : NoncontactCentral v hv S B) (s : S) (_hs : s ∈ B.verts) :
    letI : Fintype {p : α // p ≠ s.val} := Fintype.ofFinite _
    let e : {p : α // p ≠ s.val} ↪ α := Function.Embedding.subtype _
    let hw : ∀ p q, p ≠ q → 1 ≤ ‖(v ∘ e) p - (v ∘ e) q‖ :=
      fun p q hpq => hv (e p) (e q) (fun h => hpq (e.injective h))
    ∀ (T : (noncontactGraph (v ∘ e)).ConnectedComponent),
      1 < (noncontactComponentMaxEigenvalue (v ∘ e) hw T).val →
      NoncontactRobust (v ∘ e) hw T →
      ∀ {A : T.toSimpleGraph.Subgraph}, IsBlock A →
        NoncontactCentral (v ∘ e) hw T A →
        ∀ x : T, x ∈ A.verts → ∃ z : S, z.val = e x.val ∧ z ∈ B.verts ∧ z ≠ s := by
  intro e hw T hT hrobT A hA hcentralT x hx
  let : Fintype {p : α // p ≠ s.val} := Fintype.ofFinite _
  obtain ⟨T₀, _, hins, hsub⟩ := noncontact_robust_survivors v hv S hS hrob s
  have hEq : T = T₀ := by
    by_contra hne
    exact (not_lt_of_ge hT.le) (hsub T hne)
  subst T₀
  let f : T.toSimpleGraph →g S.toSimpleGraph :=
    ⟨fun p => ⟨e p.val, hins p⟩, id⟩
  have hfinj : Function.Injective f :=
    fun p q h => Subtype.ext (e.injective (congrArg (fun z : S => z.val) h))
  have hs' (z : T) : f z ≠ s := fun h => z.val.property (congrArg Subtype.val h)
  refine ⟨f x, rfl, ?_, hs' x⟩
  by_contra hxB
  obtain ⟨u, hxu, _, _, J, hxJ, _, hJ⟩ :=
    noncontact_central_block_exterior_subcritical v hv S hB hcentral hxB
  -- The survivor would be subcritical if it avoided the separating vertex.
  have occurs : ∃ t : T, f t = u := by
    by_contra h
    have havoid (p : T) : e p.val ≠ u.val := fun he => h ⟨p, Subtype.ext he⟩
    exact (not_lt_of_ge hT.le)
      (noncontact_component_subcritical_of_meets_componentDeletion v hv e hw S u T
        (fun p => (f p).property) havoid J x hxJ hJ)
  obtain ⟨t, ht⟩ := occurs
  choose D C hD hC using noncontact_robust_survivors_in_component (v ∘ e) hw T hT hrobT
  have central (a : T) (hcut : IsCutVertex T.toSimpleGraph a) (ha : a ∈ A.verts)
      (q : {z : T // z ≠ a}) (hq : q.val ∈ A.verts) : q ∈ (C a).supp := by
    let : Fintype {p : {p : α // p ≠ s.val} // p ≠ a.val} := Fintype.ofFinite _
    obtain ⟨L, hL, hqL⟩ := hcentralT ⟨a, hcut⟩ ha
    have heq : L = D a := by
      by_contra hne
      exact (not_lt_of_ge hL.le)
        (noncontact_component_subcritical_of_ne_supercritical _ _ _ _ hne (hD a))
    have hmem : componentDeletionEmbedding T a q ∈ (D a).supp := (hqL q hq).trans heq
    rw [← hC a] at hmem
    obtain ⟨z, hz, he⟩ := hmem
    exact (componentDeletionEmbedding T a).injective he ▸ hz
  -- Every second survivor that avoids the separator is disjoint from J.
  have escapes (a : T) (havoid : ∀ q : C a, f q.val.val ≠ u) (q : C a) :
      ∀ (hq : f q.val.val ≠ u), (⟨f q.val.val, hq⟩ :
        {z : S // z ≠ u}) ∉ J.supp := by
    intro hq hmem
    let : Fintype {p : {p : α // p ≠ s.val} // p ≠ a.val} := Fintype.ofFinite _
    let j : {p : {p : α // p ≠ s.val} // p ≠ a.val} ↪ α :=
      (Function.Embedding.subtype _).trans e
    have represented (p : D a) : ∃ z : C a, componentDeletionEmbedding T a z.val = p.val := by
      have hp : p.val ∈ (D a).supp := p.property
      rw [← hC a] at hp
      obtain ⟨z, hz, he⟩ := hp
      exact ⟨⟨z, hz⟩, he⟩
    have hins' (p : D a) : (noncontactGraph v).connectedComponentMk (j p.val) = S := by
      obtain ⟨z, hz⟩ := represented p
      rw [← hz]
      exact (f z.val.val).property
    have havoid' (p : D a) : j p.val ≠ u.val := by
      obtain ⟨z, hz⟩ := represented p
      rw [← hz]
      exact fun he => havoid z (Subtype.ext he)
    let p : D a :=
      ⟨componentDeletionEmbedding T a q.val, by
        change componentDeletionEmbedding T a q.val ∈ (D a).supp
        rw [← hC a]
        exact Set.mem_image_of_mem _ q.property⟩
    exact (not_lt_of_ge (hD a).le)
      (noncontact_component_subcritical_of_meets_componentDeletion v hv j _ S u (D a)
        hins' havoid' J p hmem hJ)
  have hxt : x ≠ t := fun he => hxu ((congrArg f he).trans ht)
  let g : T.toSimpleGraph.induce {z | z ≠ t} →g S.toSimpleGraph.induce {z | z ≠ u} :=
    ⟨fun z => ⟨f z.val, fun he => z.property (hfinj (he.trans ht.symm))⟩, id⟩
  have hcut : IsCutVertex T.toSimpleGraph t := by
    intro hconn
    obtain ⟨q⟩ := (C t).connected_toSimpleGraph.nonempty
    have heq := ConnectedComponent.sound ((hconn q.val ⟨x, hxt⟩).map g)
    exact escapes t (fun z => (g z.val).property) q (g q.val).property (heq.trans hxJ)
  by_cases htA : t ∈ A.verts
  · exact escapes t (fun z => (g z.val).property)
      ⟨⟨x, hxt⟩, central t hcut htA ⟨x, hxt⟩ hx⟩ hxu hxJ
  · obtain ⟨a, hta, ha, hcutA, ⟨y, hy⟩, L, htL, hdisj⟩ :=
      hA.exists_separating_cut T.connected_toSimpleGraph htA
    have hyC := central a hcutA ha y hy
    have hav (q : C a) : f q.val.val ≠ u := by
      intro he
      have hqt : q.val.val = t := hfinj (he.trans ht.symm)
      have htC : (⟨t, hta⟩ : {z : T // z ≠ a}) ∈ (C a).supp :=
        (Subtype.ext hqt : q.val = ⟨t, hta⟩) ▸ q.property
      exact hdisj ⟨y, hyC.trans (htC.symm.trans htL)⟩ hy
    let k : A.coe →g S.toSimpleGraph.induce {z | z ≠ u} :=
      ⟨fun z => ⟨f z.val, fun he => htA ((hfinj (he.trans ht.symm)) ▸ z.property)⟩,
        fun h => f.map_rel (A.hom.map_rel h)⟩
    have heq := ConnectedComponent.sound ((hA.1.1.preconnected ⟨y.val, hy⟩ ⟨x, hx⟩).map k)
    exact escapes a hav ⟨y, hyC⟩ (k ⟨y.val, hy⟩).property (heq.trans hxJ)

end Noncontact

end Erdos1084

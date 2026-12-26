module

public import Erdos1084.Recurrence
public import Erdos1084.GraphBlocks
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

namespace Erdos1084

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The integer edge excess of a subgraph. -/
noncomputable def blockExcess (B : G.Subgraph) : ℤ :=
  (B.edgeSet.ncard : ℤ) - B.verts.ncard

/-- Cyclomatic number for a connected subgraph, using natural cardinalities. -/
noncomputable def cyclomaticNumber (B : G.Subgraph) : ℕ :=
  B.edgeSet.ncard + 1 - B.verts.ncard

private theorem card_coe_edges (B : G.Subgraph) [Finite V] :
    B.coe.edgeSet.ncard = B.edgeSet.ncard := by
  rw [← B.image_coe_edgeSet_coe, Set.ncard_image_of_injective _]
  exact Sym2.map.injective Subtype.val_injective

theorem cyclomaticNumber_sub_one [Finite V] {B : G.Subgraph} (hB : B.Connected) :
    (cyclomaticNumber B : ℤ) - 1 = blockExcess B := by
  have h := hB.coe.card_vert_le_card_edgeSet_add_one
  change B.verts.ncard ≤ B.coe.edgeSet.ncard + 1 at h
  rw [card_coe_edges] at h
  unfold cyclomaticNumber blockExcess
  omega

private theorem exists_crossing_edge {H K : G.Subgraph} (hle : H ≤ K)
    (hH : H.verts.Nonempty) (hK : K.Connected) (hne : H.verts ≠ K.verts) :
    ∃ x ∈ H.verts, ∃ y ∉ H.verts, K.Adj x y := by
  by_contra! h
  obtain ⟨x, hx⟩ := hH
  have close {a b : K.verts} (p : K.coe.Walk a b) :
      a.val ∈ H.verts → b.val ∈ H.verts := by
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun ha => ih (by
        by_contra hb
        exact h _ ha _ hb hab)
  exact hne (hle.1.antisymm fun y hy =>
    (hK.coe.preconnected ⟨x, hle.1 hx⟩ ⟨y, hy⟩).elim fun p => close p hx)

/-- Within a connected supergraph, adjoining a new vertex along a crossing edge
keeps the excess constant. Once all vertices have been added, extra edges can only increase it. -/
theorem blockExcess_mono [Finite V] {H K : G.Subgraph} (hH : H.Connected)
    (hK : K.Connected) (hle : H ≤ K) : blockExcess H ≤ blockExcess K := by
  let candidates : Set G.Subgraph :=
    {L | H ≤ L ∧ L ≤ K ∧ L.Connected ∧ blockExcess H ≤ blockExcess L}
  obtain ⟨L, ⟨hHL, hLK, hL, hEx⟩, hmax⟩ :=
    (Set.toFinite candidates).exists_maximal ⟨H, le_rfl, hle, hH, le_rfl⟩
  suffices hv : L.verts = K.verts by
    have he := Set.ncard_le_ncard (Subgraph.edgeSet_mono hLK)
    unfold blockExcess at hEx ⊢
    rw [hv] at hEx
    omega
  by_contra hne
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_crossing_edge hLK hL.nonempty hK hne
  let J := G.subgraphOfAdj hxy.adj_sub
  have hJK : J ≤ K := (subgraphOfAdj_le_iff _ _).2 hxy
  have hv : (L ⊔ J).verts = insert y L.verts := by
    ext z
    simp only [Subgraph.verts_sup, J, subgraphOfAdj_verts, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    aesop
  have he : (L ⊔ J).edgeSet.ncard = L.edgeSet.ncard + 1 := by
    rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.union_singleton,
      Set.ncard_insert_of_notMem]
    exact fun h => hy ((Subgraph.mem_edgeSet.mp h).snd_mem)
  have hc : (L ⊔ J).Connected :=
    Subgraph.connected_sup hL.preconnected (Subgraph.subgraphOfAdj_connected hxy.adj_sub).preconnected
      ⟨x, hx, by simp [J]⟩
  have hex : blockExcess (L ⊔ J) = blockExcess L := by
    unfold blockExcess
    rw [hv, Set.ncard_insert_of_notMem hy, he]
    omega
  have hm := hmax (y := L ⊔ J)
    ⟨hHL.trans le_sup_left, sup_le hLK hJK, hc, hex ▸ hEx⟩ le_sup_left
  exact hy (hm.1 (by simp [hv]))

theorem cyclomaticNumber_mono [Finite V] {H K : G.Subgraph} (hH : H.Connected)
    (hK : K.Connected) (hle : H ≤ K) : cyclomaticNumber H ≤ cyclomaticNumber K := by
  have h := blockExcess_mono hH hK hle
  rw [← cyclomaticNumber_sub_one hH, ← cyclomaticNumber_sub_one hK] at h
  omega

/-- An injective homomorphism into a connected subgraph gives the same
cardinality bounds as inclusion, even when the vertex types differ. -/
theorem blockExcess_le_of_embedding {W : Type*} [Finite V] [Finite W]
    {F : SimpleGraph W} {A : F.Subgraph} {K : G.Subgraph}
    (hA : A.Connected) (hK : K.Connected) (f : A.coe →g K.coe)
    (hf : Function.Injective f) :
    blockExcess A ≤ blockExcess K ∧ A.verts.ncard ≤ K.verts.ncard := by
  let g := K.hom.comp f
  have hg : Function.Injective g := fun _ _ h => hf (Subtype.ext h)
  let J := (⊤ : A.coe.Subgraph).map g
  have hJK : J ≤ K := by
    constructor
    · rintro _ ⟨x, _, rfl⟩
      exact (f x).property
    · rintro _ _ ⟨x, y, h, rfl, rfl⟩
      exact f.map_rel h
  let φ : A.coe →g J.coe :=
    ⟨fun x => ⟨g x, ⟨x, Set.mem_univ _, rfl⟩⟩,
      fun h => ⟨_, _, h, rfl, rfl⟩⟩
  have hJ : J.Connected :=
    ⟨hA.coe.map φ (by
      rintro ⟨_, x, _, rfl⟩
      exact ⟨x, rfl⟩)⟩
  have hv : J.verts.ncard = A.verts.ncard := by
    rw [Subgraph.map_verts, Set.ncard_image_of_injective _ hg, Subgraph.verts_top,
      Set.ncard_univ]
    rfl
  have he : J.edgeSet.ncard = A.edgeSet.ncard := by
    rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective hg),
      Subgraph.edgeSet_top, card_coe_edges]
  have h := blockExcess_mono hJ hK hJK
  unfold blockExcess at h
  rw [hv, he] at h
  exact ⟨h, hv ▸ Set.ncard_le_ncard hJK.1⟩

/-- A block with a surviving vertex stays connected after deleting one of its vertices. -/
theorem IsBlock.connected_after_delete {B : G.Subgraph} (hB : IsBlock B)
    {s : V} (hs : s ∈ B.verts) (hne : (B.verts \ {s}).Nonempty) :
    (B.induce (B.verts \ {s})).Connected := by
  exact Subgraph.connected_iff.mpr ⟨hB.1.2 s hs, hne⟩

/-- Deletion removes the incident edges and exactly one vertex. -/
theorem blockExcess_delete [Finite V] (B : G.Subgraph) (s : B.verts) :
    blockExcess (B.deleteVerts {s.val}) = blockExcess B - (B.coe.neighborSet s).ncard + 1 := by
  classical
  let : Fintype B.verts := Fintype.ofFinite B.verts
  let : DecidableRel B.coe.Adj := Classical.decRel _
  let D := B.deleteVerts {s.val}
  let : Fintype D.verts := Fintype.ofFinite _
  let : Fintype ({s}ᶜ : Set B.verts) := Fintype.ofFinite _
  have hcard := Set.ncard_sdiff_singleton_add_one s.property
  have he : D.edgeSet.ncard = B.edgeSet.ncard - (B.coe.neighborSet s).ncard := by
    let e : D.coe ≃g B.coe.induce ({s}ᶜ : Set B.verts) :=
      by
        have hset : {x : B.verts | x.val ∈ B.verts \ {s.val}} = {s}ᶜ := by
          ext x
          simp [Subtype.ext_iff]
        rw [← hset]
        exact B.coeInduceIso _ Set.sdiff_subset
    have hiso := e.card_edgeFinset_eq
    have hind := B.coe.card_edgeFinset_induce_compl_singleton s
    have hdel := B.coe.card_edgeFinset_deleteIncidenceSet s
    simp only [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card'] at hiso hind hdel
    rw [← B.coe.ncard_neighborSet] at hdel
    rw [← card_coe_edges D, hiso, hind, hdel, card_coe_edges]
  have hdeg := B.coe.degree_le_card_edgeFinset s
  rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card', card_coe_edges,
    ← B.coe.ncard_neighborSet] at hdeg
  change blockExcess D = _
  unfold blockExcess
  change (D.edgeSet.ncard : ℤ) - ((B.verts \ {s.val}).ncard : ℤ) = _
  rw [he]
  omega

/-- Deleting a vertex from a block with a survivor lowers its cyclomatic
number by the degree of the deleted vertex minus one. -/
theorem IsBlock.cyclomaticNumber_delete [Finite V] {B : G.Subgraph} (hB : IsBlock B)
    (s : B.verts) (hne : (B.verts \ {s.val}).Nonempty) :
    (cyclomaticNumber (B.deleteVerts {s.val}) : ℤ) =
      (cyclomaticNumber B : ℤ) - (B.coe.neighborSet s).ncard + 1 := by
  have hd := blockExcess_delete B s
  have hD : (B.deleteVerts {s.val}).Connected := hB.connected_after_delete s.property hne
  rw [← cyclomaticNumber_sub_one hD, ← cyclomaticNumber_sub_one hB.1.1] at hd
  linarith

private theorem cycle_copy_is_iso {K : SimpleGraph V} [Finite V] {n : ℕ}
    (hK : K.Connected) (f : Copy (cycleGraph (n + 3)) K)
    (hdeg : ∀ x, (K.neighborSet x).ncard ≤ 2) :
    Nonempty (cycleGraph (n + 3) ≃g K) := by
  have hlift (i : Fin (n + 3)) {x : V} (hx : K.Adj (f i) x) :
      ∃ j, (cycleGraph (n + 3)).Adj i j ∧ f j = x := by
    let g := f.mapNeighborSet i
    have hcycle : ((cycleGraph (n + 3)).neighborSet i).ncard = 2 := by
      rw [ncard_neighborSet, cycleGraph_degree_three_le]
    have hcard := Nat.card_le_card_of_injective g g.injective
    change ((cycleGraph (n + 3)).neighborSet i).ncard ≤ (K.neighborSet (f i)).ncard at hcard
    have hg : Function.Bijective g := (Nat.bijective_iff_injective_and_card g).mpr
      ⟨g.injective, by
        change ((cycleGraph (n + 3)).neighborSet i).ncard = (K.neighborSet (f i)).ncard
        have := hdeg (f i)
        omega⟩
    obtain ⟨j, hj⟩ := hg.surjective ⟨x, hx⟩
    exact ⟨j.val, j.property, congrArg Subtype.val hj⟩
  have hwalk {x y : V} (p : K.Walk x y) : x ∈ Set.range f → y ∈ Set.range f := by
    induction p with
    | nil => exact id
    | cons h _ ih =>
      rintro ⟨i, rfl⟩
      obtain ⟨j, _, hj⟩ := hlift i h
      exact ih ⟨j, hj⟩
  have hsurj : Function.Surjective f := fun x =>
    (hK.preconnected (f 0) x).elim fun p => hwalk p ⟨0, rfl⟩
  refine ⟨⟨Equiv.ofBijective f ⟨f.injective, hsurj⟩, ?_⟩⟩
  intro i j
  change K.Adj (f i) (f j) ↔ (cycleGraph (n + 3)).Adj i j
  refine ⟨fun h => ?_, fun h => f.toHom.map_adj h⟩
  obtain ⟨k, hk, hkj⟩ := hlift i h
  exact f.injective hkj ▸ hk

/-- A block of cyclomatic number at most one is an isolated vertex, a single
edge, or a cycle of length at least three. Maximality forces a singleton
block's vertex to be isolated in the ambient graph. -/
theorem IsBlock.singleton_or_edge_or_cycle_of_cyclomaticNumber_le_one [Finite V]
    {B : G.Subgraph} (hB : IsBlock B) (hβ : cyclomaticNumber B ≤ 1) :
    (∃ a, B = G.singletonSubgraph a ∧ G.neighborSet a = ∅) ∨
      (∃ (a b : V) (hab : G.Adj a b), B = G.subgraphOfAdj hab) ∨
      (∃ n : ℕ, Nonempty (cycleGraph (n + 3) ≃g B.coe)) := by
  classical
  let : Nonempty B.verts := hB.1.1.coe.nonempty
  rcases subsingleton_or_nontrivial B.verts with hsingle | hnontrivial
  · let : Subsingleton B.verts := hsingle
    obtain ⟨a, ha⟩ := hB.1.1.nonempty
    have hv : B.verts = {a} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ha, fun x hx => congrArg Subtype.val
        (Subsingleton.elim (⟨x, hx⟩ : B.verts) ⟨a, ha⟩)⟩
    have heq := (eq_singletonSubgraph_iff_verts_eq B).mpr hv
    refine Or.inl ⟨a, heq, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro b hab
    obtain ⟨A, hA, hab'⟩ := exists_block_containing_edge (show G.Adj a b from hab)
    have hle : B ≤ A := heq ▸ (singletonSubgraph_le_iff a A).mpr hab'.fst_mem
    have hb := hab'.snd_mem
    rw [← hle.antisymm (hB.2 hA.1 hle), hv] at hb
    exact (show G.Adj a b from hab).ne.symm hb
  · let : Nontrivial B.verts := hnontrivial
    -- The deletion leaves a connected graph with nonnegative cyclomatic number.
    have hdeg (x : B.verts) : (B.coe.neighborSet x).ncard ≤ cyclomaticNumber B + 1 := by
      obtain ⟨y, hy⟩ := exists_ne x
      have hsurvive : (B.verts \ {x.val}).Nonempty :=
        ⟨y.val, y.property, fun h => hy (Subtype.ext h)⟩
      have hd := hB.cyclomaticNumber_delete x hsurvive
      omega
    have hex := cyclomaticNumber_sub_one hB.1.1
    unfold blockExcess at hex
    by_cases hzero : cyclomaticNumber B = 0
    · -- The degree bound and the degree sum give at most one edge.
      let : Fintype B.verts := Fintype.ofFinite _
      let : DecidableRel B.coe.Adj := Classical.decRel _
      have hsum : 2 * B.edgeSet.ncard ≤ B.verts.ncard := by
        rw [← card_coe_edges, Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset,
          ← B.coe.sum_degrees_eq_twice_card_edges, ← Set.fintypeCard_eq_ncard]
        simpa using (Finset.sum_le_card_nsmul Finset.univ (fun x => B.coe.degree x) 1 fun x _ => by
          rw [← ncard_neighborSet]
          simpa [hzero] using hdeg x)
      obtain ⟨a⟩ := hB.1.1.coe.nonempty
      obtain ⟨b, hab⟩ := hB.1.1.coe.preconnected.exists_adj_of_nontrivial a
      have hab' : B.Adj a.val b.val := hab
      let J := G.subgraphOfAdj hab'.adj_sub
      have hle : J ≤ B := subgraphOfAdj_le_of_adj B hab'
      have hv : J.verts = B.verts := Set.eq_of_subset_of_ncard_le hle.1 (by
        dsimp [J]
        rw [subgraphOfAdj_verts, Set.ncard_pair (fun h => hab.ne (Subtype.ext h))]
        omega)
      have he : J.edgeSet = B.edgeSet := Set.eq_of_subset_of_ncard_le (Subgraph.edgeSet_mono hle)
        (by
          simp only [J, edgeSet_subgraphOfAdj, Set.ncard_singleton]
          omega)
      have hBJ : B ≤ J := ⟨hv.ge, fun {_ _} hxy =>
        Subgraph.mem_edgeSet.mp (he.symm ▸ Subgraph.mem_edgeSet.mpr hxy)⟩
      exact Or.inr (Or.inl ⟨a.val, b.val, hab'.adj_sub, hBJ.antisymm hle⟩)
    · -- With as many edges as vertices, the graph contains a cycle.
      have hcard : Nat.card B.verts ≤ B.coe.edgeSet.ncard := by
        change B.verts.ncard ≤ B.coe.edgeSet.ncard
        rw [card_coe_edges]
        omega
      obtain ⟨a, p, hp⟩ := exists_isCycle_of_card_le hcard
      let n := p.length - 3
      have hn : n + 3 = p.length := by have := hp.three_le_length; omega
      have hcopy : cycleGraph (n + 3) ⊑ B.coe :=
        (cycleGraph_isContained_iff (by omega)).mpr ⟨a, p, hp, hn.symm⟩
      obtain ⟨f⟩ := hcopy
      exact Or.inr (Or.inr ⟨n,
        cycle_copy_is_iso hB.1.1.coe f fun x => (hdeg x).trans (by omega)⟩)

/-- The ceiling of the average degree is bounded by an attained maximum degree. -/
theorem exists_max_degree_ge_ceiling (K : SimpleGraph V) [Fintype V] [Nonempty V]
    [DecidableRel K.Adj] :
    ∃ s : V, (∀ x, K.degree x ≤ K.degree s) ∧
      (2 * (K.edgeSet.ncard : ℤ) + (Fintype.card V : ℤ) - 1) / Fintype.card V ≤
        (K.degree s : ℤ) := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ (fun x => K.degree x) Finset.univ_nonempty
  have hdeg x := hs x (Finset.mem_univ x)
  refine ⟨s, hdeg, (Int.ediv_le_iff_le_mul (by exact_mod_cast Fintype.card_pos)).2 ?_⟩
  have hsum : 2 * K.edgeSet.ncard ≤ Fintype.card V * K.degree s := by
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset, ← K.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_le_card_nsmul _ _ _ (fun x _ => hdeg x)
  have hz : (2 * (K.edgeSet.ncard : ℤ)) ≤
      (Fintype.card V : ℤ) * (K.degree s : ℤ) := by exact_mod_cast hsum
  rw [mul_comm (K.degree s : ℤ)]
  omega

/-- A maximum-degree deletion realizes one step of the recurrence for every
connected subgraph of the surviving block. -/
theorem IsBlock.exists_recurrence_delete [Finite V] {B : G.Subgraph} (hB : IsBlock B)
    {C N : ℤ} (hc : 0 ≤ blockExcess B) (hC : blockExcess B ≤ C)
    (hN : (B.verts.ncard : ℤ) ≤ N) :
    ∃ s : B.verts, (∀ x : B.verts, (B.coe.neighborSet x).ncard ≤
        (B.coe.neighborSet s).ncard) ∧
      (B.deleteVerts {s.val}).Connected ∧
      ∀ {A : G.Subgraph}, A.Connected → A ≤ B.deleteVerts {s.val} →
        blockExcess A ≤ C - 1 - (2*C+N-1)/N ∧ (A.verts.ncard : ℤ) ≤ N-1 := by
  classical
  let : Fintype B.verts := Fintype.ofFinite _
  let : Nonempty B.verts := hB.1.1.coe.nonempty
  let : DecidableRel B.coe.Adj := Classical.decRel _
  have hbcard : Fintype.card B.verts = B.verts.ncard := Set.fintypeCard_eq_ncard _
  have hbpos : (0 : ℤ) < B.verts.ncard := by
    exact_mod_cast ((Set.ncard_pos (Set.toFinite _)).mpr hB.1.1.nonempty)
  obtain ⟨s, hmax, hdeg⟩ := exists_max_degree_ge_ceiling B.coe
  let b : ℤ := B.verts.ncard
  let c := blockExcess B
  have hdeg' : (2 * (B.edgeSet.ncard : ℤ) + b - 1)/b ≤
      ((B.coe.neighborSet s).ncard : ℤ) := by
    simpa only [b, card_coe_edges, hbcard, ← SimpleGraph.ncard_neighborSet] using hdeg
  have hnum : 2 * (B.edgeSet.ncard : ℤ) + b - 1 = (2*c+b-1) + b*2 := by
    dsimp [c, b, blockExcess]
    ring
  rw [hnum, Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < b from hbpos))] at hdeg'
  have hq : 0 ≤ (2*c+b-1)/b := Int.ediv_nonneg (by omega) hbpos.le
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (show 0 < (B.coe.neighborSet s).ncard by omega)
  have hxs : x.val ≠ s.val := fun h => (show B.coe.Adj s x from hx).ne (Subtype.ext h.symm)
  have hsurvive : (B.verts \ {s.val}).Nonempty := ⟨x.val, x.property, hxs⟩
  have hconn : (B.deleteVerts {s.val}).Connected :=
    hB.connected_after_delete s.property hsurvive
  have hverts := Set.ncard_sdiff_singleton_add_one s.property
  have hb : 2 ≤ b := by
    have := (Set.ncard_pos (Set.toFinite _)).mpr hsurvive
    omega
  refine ⟨s, fun y => by simpa only [← SimpleGraph.ncard_neighborSet] using hmax y,
    hconn, ?_⟩
  intro A hA hle
  constructor
  · have hm := blockExcess_mono hA hconn hle
    have hd := blockExcess_delete B s
    exact (show blockExcess A ≤ c-1-(2*c+b-1)/b by omega).trans
      (recurrence_excess_mono hc hb hC hN)
  · have hm := Set.ncard_le_ncard hle.1
    change A.verts.ncard ≤ (B.verts \ {s.val}).ncard at hm
    omega

end Erdos1084

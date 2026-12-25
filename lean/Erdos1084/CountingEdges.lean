module

public import Erdos1084.CountingComponents

@[expose] public section

/-! The four edge families in counting lemma (v). -/
namespace Erdos1084

open scoped Finset
open Module (finrank)

variable {α : Type*} [Fintype α]

open Classical in
/-- The ambient edges with both endpoints in a finite vertex set. -/
noncomputable def internalEdges (G : SimpleGraph α) (B : Finset α) : Finset (Sym2 α) :=
  G.edgeFinset ∩ B.sym2

open Classical in
/-- Deleting a chosen endpoint of each internal edge leaves an independent set. -/
theorem card_le_internalEdges_add_of_independent_bound
    (G : SimpleGraph α) (B : Finset α) (k : ℕ)
    (h : ∀ I : Finset α, I ⊆ B →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ k) :
    B.card ≤ (internalEdges G B).card + k := by
  classical
  let edges := internalEdges G B
  let removed := edges.image (fun e => e.out.1)
  have hind : ∀ x ∈ B \ removed, ∀ y ∈ B \ removed, ¬ G.Adj x y := by
    intro x hx y hy hadj
    have he : s(x, y) ∈ edges := by
      exact Finset.mem_inter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj,
        Finset.mk_mem_sym2_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hy).1⟩⟩
    have hmem : (s(x, y) : Sym2 α).out.1 ∈ removed := Finset.mem_image_of_mem _ he
    rcases Sym2.mem_iff.mp (Sym2.out_fst_mem (s(x, y) : Sym2 α)) with heq | heq
    · exact (Finset.mem_sdiff.mp hx).2 (heq ▸ hmem)
    · exact (Finset.mem_sdiff.mp hy).2 (heq ▸ hmem)
  have hleft := h (B \ removed) Finset.sdiff_subset hind
  have hremoved : removed.card ≤ edges.card := Finset.card_image_le
  have hsplit : B.card ≤ (B \ removed).card + removed.card :=
    Finset.card_le_card_sdiff_add_card
  change B.card ≤ edges.card + k
  omega

open Classical in
/-- A component of the induced graph on `Z` has an edge to the complement of
`Z` if its ambient component contains a vertex outside `Z`. -/
theorem induced_component_adj_compl (G : SimpleGraph α) (Z : Set α)
    (K : (G.induce Z).ConnectedComponent) (p : K) {r : α} (hr : r ∉ Z)
    (hreach : G.Reachable p.val.val r) :
    ∃ (q : K) (x : α), x ∉ Z ∧ G.Adj x q.val.val := by
  by_contra hnone
  have hclosed {a b : α} (ha : ∃ q : K, q.val.val = a) (hab : G.Adj a b) :
      ∃ q : K, q.val.val = b := by
    obtain ⟨q, rfl⟩ := ha
    by_cases hb : b ∈ Z
    · have hmk : (G.induce Z).connectedComponentMk q.val =
          (G.induce Z).connectedComponentMk ⟨b, hb⟩ :=
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (G := G.induce Z) (v := q.val) (w := ⟨b, hb⟩) hab
      exact ⟨⟨⟨b, hb⟩, hmk.symm.trans q.property⟩, rfl⟩
    · exact (hnone ⟨q, b, hb, hab.symm⟩).elim
  have hchain {b : α} (hb : Relation.ReflTransGen G.Adj p.val.val b) :
      ∃ q : K, q.val.val = b := by
    induction hb with
    | refl => exact ⟨p, rfl⟩
    | tail _ hab ih => exact hclosed ih hab
  obtain ⟨q, rfl⟩ := hchain ((G.reachable_iff_reflTransGen _ _).mp hreach)
  exact hr q.val.property

open Classical in
/-- Count the internal edges using connected components of a larger restriction. -/
theorem card_le_internalEdges_add_components
    (G : SimpleGraph α) (Z : Set α) (B : Finset α)
    (C : Finset (G.induce Z).ConnectedComponent) (hBZ : ∀ b ∈ B, b ∈ Z)
    (hcover : ∀ b : Z, b.val ∈ B → (G.induce Z).connectedComponentMk b ∈ C)
    (hinside : ∀ K ∈ C, ∀ b : K, b.val.val ∈ B) :
    B.card ≤ (internalEdges G B).card + C.card := by
  classical
  let H := G.induce Z
  letI (K : C) : Fintype K.val := Fintype.ofFinite _
  letI (K : C) : Fintype K.val.toSimpleGraph.edgeSet := Fintype.ofFinite _
  let vertices (K : C) := ↥K.val
  let edges (K : C) := ↥K.val.toSimpleGraph.edgeSet
  let vertexMap (b : B) : Sigma vertices := by
    let z : Z := ⟨b.val, hBZ b.val b.property⟩
    exact ⟨⟨H.connectedComponentMk z, hcover z b.property⟩, ⟨z, rfl⟩⟩
  have hv : B.card ≤ Fintype.card (Sigma vertices) := by
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective vertexMap
    intro b c h
    exact Subtype.ext (congrArg (fun x : Sigma vertices => x.2.val.val) h)
  let forget (K : C) (b : vertices K) : α := b.val.val
  have hforget (K : C) : Function.Injective (forget K) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  let edgeMap (b : Sigma edges) : Sym2 α := Sym2.map (forget b.1) b.2.val
  have hmap (b : Sigma edges) : edgeMap b ∈ internalEdges G B := by
    have he := b.2.property
    obtain ⟨x, y, hxy⟩ : ∃ x y : vertices b.1, s(x, y) = b.2.val :=
      ⟨b.2.val.out.1, b.2.val.out.2, b.2.val.out_eq⟩
    rw [← hxy] at he
    change G.Adj (forget b.1 x) (forget b.1 y) at he
    have hem : edgeMap b = s(forget b.1 x, forget b.1 y) := by
      change Sym2.map (forget b.1) b.2.val = _
      rw [← hxy, Sym2.map_mk]
    rw [hem]
    exact Finset.mem_inter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he,
      Finset.mk_mem_sym2_iff.mpr ⟨hinside _ b.1.property x, hinside _ b.1.property y⟩⟩
  have hinj : Function.Injective edgeMap := by
    intro b c h
    let x := b.2.val.out.1
    have hx : forget b.1 x ∈ edgeMap b := Sym2.mem_map.mpr ⟨x, Sym2.out_fst_mem _, rfl⟩
    rw [h] at hx
    obtain ⟨y, _, hy⟩ := Sym2.mem_map.mp hx
    have hK : b.1 = c.1 := by
      apply Subtype.ext
      exact x.property.symm.trans
        ((congrArg H.connectedComponentMk (Subtype.ext hy.symm)).trans y.property)
    obtain ⟨K, e⟩ := b
    obtain ⟨L, f⟩ := c
    change K = L at hK
    subst L
    exact congrArg (Sigma.mk K) (Subtype.ext (Sym2.map.injective (hforget K) h))
  have he : Fintype.card (Sigma edges) ≤ (internalEdges G B).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective
      (fun b => ⟨edgeMap b, hmap b⟩) (fun _ _ h => hinj (congrArg Subtype.val h))
  have hsum : Fintype.card (Sigma vertices) ≤ Fintype.card (Sigma edges) + C.card := by
    rw [Fintype.card_sigma, Fintype.card_sigma]
    calc
      _ ≤ ∑ K : C, (Fintype.card (edges K) + 1) := by
        apply Finset.sum_le_sum
        intro K _
        simpa [vertices, edges, Nat.card_eq_fintype_card] using
          K.val.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
      _ = _ := by simp [Finset.sum_add_distrib]
  omega

open Classical in
/-- Edges from `R` into the selected connected components of `G[Z]`. -/
noncomputable def componentCrossEdges (G : SimpleGraph α) (Z : Set α) (R : Finset α)
    (C : Finset (G.induce Z).ConnectedComponent) : Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => ∃ r ∈ R, ∃ z : Z,
    (G.induce Z).connectedComponentMk z ∈ C ∧ e = s(r, z.val)

open Classical in
/-- Distinct pairs of a vertex in `R` and a component of `G[Z]` give distinct
edges when each pair is assigned an adjacent vertex of that component. -/
theorem card_le_componentCrossEdges {ι : Type*} [Fintype ι]
    (G : SimpleGraph α) (Z : Set α) (R : Finset α)
    (C : Finset (G.induce Z).ConnectedComponent) (hRZ : ∀ r ∈ R, r ∉ Z)
    (r : ι → R) (K : ι → C) (q : ∀ i, (K i).val)
    (hAdj : ∀ i, G.Adj (r i).val (q i).val.val)
    (hInj : Function.Injective fun i => (r i, K i)) :
    Fintype.card ι ≤ (componentCrossEdges G Z R C).card := by
  rw [← Fintype.card_coe]
  let f (i : ι) : Sym2 α := s((r i).val, (q i).val.val)
  have hcomponent (i : ι) : (G.induce Z).connectedComponentMk (q i).val ∈ C := by
    rw [(q i).property]
    exact (K i).property
  have hmem (i : ι) : f i ∈ componentCrossEdges G Z R C :=
    Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hAdj i),
      (r i).val, (r i).property, (q i).val, hcomponent i, rfl⟩
  apply Fintype.card_le_of_injective (fun i => (⟨f i, hmem i⟩ :
    componentCrossEdges G Z R C))
  intro i j h
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h : f i = f j) with ⟨hr, hq⟩ | ⟨hr, _⟩
  · apply hInj
    apply Prod.ext (Subtype.ext hr)
    apply Subtype.ext
    exact (q i).property.symm.trans
      ((congrArg (G.induce Z).connectedComponentMk (Subtype.ext hq)).trans (q j).property)
  · exact (hRZ (r i).val (r i).property (hr.symm ▸ (q j).val.property)).elim

set_option maxHeartbeats 600000 in
open Classical in
/-- The four edge families give the counting bound for the partition
`R, B, W`, with critical components `A` and subcritical components `U`
of the restriction to `Z` lying inside `B`. -/
theorem four_family_edge_count
    (G : SimpleGraph α) (Z : Set α) (R B W : Finset α)
    (A U : Finset (G.induce Z).ConnectedComponent) (k : ℕ)
    (hR : R.Nonempty) (hRZ : ∀ r ∈ R, r ∉ Z) (hBZ : ∀ b ∈ B, b ∈ Z)
    (hBW : Disjoint B W) (hRW : Disjoint R W) (hpart : B ∪ (R ∪ W) = Finset.univ)
    (hAU : Disjoint A U)
    (hcover : ∀ b : Z, b.val ∈ B → (G.induce Z).connectedComponentMk b ∈ A ∪ U)
    (hinside : ∀ K ∈ A ∪ U, ∀ b : K, b.val.val ∈ B)
    (hsub : ∀ K ∈ U, ∃ (r : R) (q : K), G.Adj r.val q.val.val)
    (hcrit : ∀ (r : R) (K : A), ∃ q : K.val, G.Adj r.val q.val.val)
    (hind : ∀ I : Finset α, I ⊆ R ∪ W →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ k) :
    (R.card - 1) * A.card + (Fintype.card α - R.card - W.card) +
      (R.card + W.card - k) ≤ G.edgeFinset.card := by
  classical
  let eB := internalEdges G B
  let eU := componentCrossEdges G Z R U
  let eA := componentCrossEdges G Z R A
  let eRW := internalEdges G (R ∪ W)
  have hBRW : Disjoint B (R ∪ W) := Finset.disjoint_left.mpr fun x hb hx => by
    rcases Finset.mem_union.mp hx with hr | hw
    · exact hRZ x hr (hBZ x hb)
    · exact Finset.disjoint_left.mp hBW hb hw
  have hb : B.card ≤ eB.card + (A ∪ U).card :=
    card_le_internalEdges_add_components G Z B (A ∪ U) hBZ hcover hinside
  rw [Finset.card_union_of_disjoint hAU] at hb
  have hu : U.card ≤ eU.card := by
    have hex (K : U) : ∃ (r : R) (q : K.val), G.Adj r.val q.val.val :=
      hsub K.val K.property
    choose r q hq using hex
    simpa [eU] using card_le_componentCrossEdges G Z R U hRZ r id q hq
      (fun _ _ h => congrArg Prod.snd h)
  have ha : R.card * A.card ≤ eA.card := by
    have hex (x : R × A) : ∃ q : x.2.val, G.Adj x.1.val q.val.val := hcrit x.1 x.2
    choose q hq using hex
    simpa [eA, Fintype.card_prod] using
      card_le_componentCrossEdges G Z R A hRZ Prod.fst Prod.snd q hq (fun _ _ h => h)
  have hrw := card_le_internalEdges_add_of_independent_bound G (R ∪ W) k hind
  rw [Finset.card_union_of_disjoint hRW] at hrw
  have hcard : B.card + (R.card + W.card) = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hRW, ← Finset.card_union_of_disjoint hBRW,
      hpart, Finset.card_univ]
  have hmul : (R.card - 1) * A.card + A.card = R.card * A.card := by
    calc
      _ = (R.card - 1 + 1) * A.card := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (Finset.card_pos.mpr hR)]
  have hinternal {D : Finset α} {e : Sym2 α} (he : e ∈ internalEdges G D)
      {x : α} (hx : x ∈ e) : x ∈ D :=
    Finset.mem_sym2_iff.mp (Finset.mem_inter.mp he).2 x hx
  have hBC (C : Finset (G.induce Z).ConnectedComponent) :
      Disjoint eB (componentCrossEdges G Z R C) := by
    apply Finset.disjoint_left.mpr
    intro e heB heC
    obtain ⟨r, hr, z, _, rfl⟩ := (Finset.mem_filter.mp heC).2
    exact hRZ r hr (hBZ r (hinternal heB (Sym2.mem_mk_left _ _)))
  have hCRW (C : Finset (G.induce Z).ConnectedComponent) (hC : C ⊆ A ∪ U) :
      Disjoint (componentCrossEdges G Z R C) eRW := by
    apply Finset.disjoint_left.mpr
    intro e heC heRW
    obtain ⟨r, _, z, hz, rfl⟩ := (Finset.mem_filter.mp heC).2
    exact Finset.disjoint_left.mp hBRW
      (hinside _ (hC hz) ⟨z, rfl⟩) (hinternal heRW (Sym2.mem_mk_right _ _))
  have hUA : Disjoint eU eA := by
    apply Finset.disjoint_left.mpr
    intro e heU heA
    obtain ⟨r, hr, z, hz, he⟩ := (Finset.mem_filter.mp heU).2
    obtain ⟨r', _, z', hz', he'⟩ := (Finset.mem_filter.mp heA).2
    rcases Sym2.eq_iff.mp (he.symm.trans he') with ⟨_, hzz⟩ | ⟨hrz, _⟩
    · have hzz' : z = z' := Subtype.ext hzz
      exact Finset.disjoint_left.mp hAU (hzz'.symm ▸ hz') hz
    · exact hRZ r hr (hrz.symm ▸ z'.property)
  have hBR : Disjoint eB eRW := by
    apply Finset.disjoint_left.mpr
    intro e heB heRW
    exact Finset.disjoint_left.mp hBRW
      (hinternal heB (Sym2.out_fst_mem e)) (hinternal heRW (Sym2.out_fst_mem e))
  have hd₁ : Disjoint (eB ∪ eU) eA := Finset.disjoint_union_left.mpr ⟨hBC A, hUA⟩
  have hd₂ : Disjoint ((eB ∪ eU) ∪ eA) eRW := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hBR, hCRW U Finset.subset_union_right⟩,
      hCRW A Finset.subset_union_left⟩
  have htotal : ((eB ∪ eU) ∪ eA ∪ eRW).card ≤ G.edgeFinset.card := by
    apply Finset.card_le_card
    exact Finset.union_subset
      (Finset.union_subset (Finset.union_subset Finset.inter_subset_left
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _)) Finset.inter_subset_left
  rw [Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁,
    Finset.card_union_of_disjoint (hBC U)] at htotal
  change R.card + W.card ≤ eRW.card + k at hrw
  have hBcard : Fintype.card α - R.card - W.card = B.card := by
    rw [Nat.sub_sub, ← hcard, Nat.add_sub_cancel]
  have hRWedges : R.card + W.card - k ≤ eRW.card :=
    Nat.sub_le_iff_le_add.mpr hrw
  have hcovered : (R.card - 1) * A.card + B.card ≤ eB.card + eU.card + eA.card := by
    calc
      _ ≤ (R.card - 1) * A.card + (eB.card + (A.card + U.card)) :=
        Nat.add_le_add_left hb _
      _ = eB.card + U.card + R.card * A.card := by
        rw [← hmul]
        ac_rfl
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left hu _) ha
  rw [hBcard]
  exact Nat.le_trans (Nat.add_le_add hcovered hRWedges) htotal

section Equidistant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite family at pairwise unit distance has at most `dim E + 1` points. -/
theorem unit_equidistant_card_le (v : α → E)
    (hunit : ∀ p q, p ≠ q → ‖v p - v q‖ = 1) :
    Fintype.card α ≤ finrank ℝ E + 1 := by
  classical
  have hker : LinearMap.ker (affineRelationMap v) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hzero := ((mem_affineRelation_iff v x).mp hx).2
    have hrow (p : α) : (∑ q, distanceKernel v p q * x q) = x p := by
      rw [Finset.sum_eq_single p]
      · simp [distanceKernel]
      · intro q _ hqp
        simp [distanceKernel, hunit p q hqp.symm]
      · simp
    rw [distanceBilinear_self] at hzero
    simp only [hrow, ← pow_two] at hzero
    by_contra hnonzero
    have hxne : x ≠ 0 := by simpa using hnonzero
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hxne
    exact (ne_of_gt (sum_sq_pos_of_exists_ne_zero x ⟨p, hp⟩)) hzero
  have hdim := affineRelation_dimension v
  rw [hker, finrank_bot, zero_add] at hdim
  exact hdim

end Equidistant

end Erdos1084

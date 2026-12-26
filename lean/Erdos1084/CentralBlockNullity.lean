module

public import Erdos1084.CentralBlockNesting
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-! Eliminating the exterior coordinates in the central-block lemma. -/

namespace Erdos1084

open SimpleGraph
open scoped Finset
open Module (finrank)

variable {ι α E : Type*} [Fintype ι] [Fintype α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a component of the deletion of `u`, the restricted null vector
satisfies the inhomogeneous equation with boundary value `y u`. -/
theorem distanceNullspace_row_of_deleted_component (w : ι → E)
    (hw : ∀ p q, p ≠ q → 1 ≤ ‖w p - w q‖) (u : ι)
    (J : ((noncontactGraph w).induce {z | z ≠ u}).ConnectedComponent)
    (y : ι → ℝ) (hy : y ∈ distanceNullspace w) :
    letI : Fintype J := Fintype.ofFinite J
    ∀ p : J, ∑ q : J, distanceKernel (fun z : J => w z.val.val) p q * y q.val.val =
      noncontactMatrix w p.val.val u * y u := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let e : J ↪ ι :=
    (Function.Embedding.subtype _).trans (Function.Embedding.subtype _)
  intro p
  let f (q : ι) := distanceKernel w (e p) q * y q
  have hsum : ∑ q : J, f (e q) = ∑ q ∈ Finset.univ.erase u, f q := by
    rw [← Finset.sum_map]
    apply Finset.sum_subset
    · intro q hq
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hq
      exact Finset.mem_erase.mpr ⟨z.val.property, Finset.mem_univ _⟩
    · intro q hq hn
      have hqu := (Finset.mem_erase.mp hq).1
      have hpq : e p ≠ q := by
        intro he
        exact hn (Finset.mem_map.mpr ⟨p, Finset.mem_univ _, he⟩)
      have hnAdj : ¬ (noncontactGraph w).Adj (e p) q := by
        intro hadj
        let z : {z : ι // z ≠ u} := ⟨q, hqu⟩
        have hmem : z ∈ J.supp :=
          (ConnectedComponent.connectedComponentMk_eq_of_adj
            (G := (noncontactGraph w).induce {z | z ≠ u})
            (v := z) (w := p.val) hadj.symm).trans p.property
        exact hn (Finset.mem_map.mpr ⟨⟨z, hmem⟩, Finset.mem_univ _, rfl⟩)
      have hunit : ‖w (e p) - w q‖ = 1 :=
        le_antisymm (le_of_not_gt hnAdj) (hw _ _ hpq)
      simp [f, distanceKernel, hunit]
  change ∑ q : J, f (e q) = noncontactMatrix w (e p) u * y u
  rw [hsum]
  have hrow := (mem_distanceNullspace_iff w y).mp hy (e p)
  have heq := Finset.sum_erase_add (f := f) (s := Finset.univ) (Finset.mem_univ u)
  change ∑ q ∈ Finset.univ.erase u, f q + f u = ∑ q, f q at heq
  have hsumzero : ∑ q, f q = 0 := hrow
  rw [hsumzero] at heq
  have hentry : f u = -(noncontactMatrix w (e p) u * y u) := by
    have hne : e p ≠ u := p.val.property
    simp only [f, distanceKernel, noncontactMatrix, ite_eq_right hne]
    ring
  linarith only [heq, hentry]

/-- On a subcritical exterior component, every null vector restricts to the
same vector times its coordinate at the separator. -/
theorem distanceNullspace_deleted_component_solution (w : ι → E)
    (hw : ∀ p q, p ≠ q → 1 ≤ ‖w p - w q‖) (u : ι) :
    letI : Fintype {z : ι // z ≠ u} := Fintype.ofFinite _
    let w' := fun z : {z : ι // z ≠ u} => w z.val
    let hw' : ∀ p q, p ≠ q → 1 ≤ ‖w' p - w' q‖ :=
      fun p q hpq => hw p.val q.val (fun h => hpq (Subtype.ext h))
    ∀ J : (noncontactGraph w').ConnectedComponent,
      (noncontactComponentMaxEigenvalue w' hw' J).val < 1 →
      ∃ a : J → ℝ, ∀ (y : ι → ℝ), y ∈ distanceNullspace w →
        ∀ p : J, y p.val.val = y u * a p := by
  classical
  intro w' hw' J hJ
  let : Fintype J := Fintype.ofFinite J
  let points (p : J) := w p.val.val
  let L : (J → ℝ) →ₗ[ℝ] J → ℝ := (distanceKernel points).toLin'
  obtain ⟨_, _, _, hbound⟩ := (noncontactComponentMaxEigenvalue w' hw' J).property
  have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp
    (distanceNullspace_eq_bot_of_subcritical points _ hJ hbound)
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.mp hinj
    (fun p => noncontactMatrix w p.val.val u)
  refine ⟨a, fun y hy p => ?_⟩
  have heq : (fun q : J => y q.val.val) = y u • a := by
    apply hinj
    rw [map_smul, ha]
    ext q
    rw [Matrix.toLin'_apply]
    change (∑ r : J, distanceKernel points q r * y r.val.val) =
      y u * noncontactMatrix w q.val.val u
    exact (distanceNullspace_row_of_deleted_component w hw u J y hy q).trans (mul_comm _ _)
  exact congrFun heq p

/-- Restricting null vectors on the component to the central block is injective. -/
theorem noncontact_central_block_nullspace_restrict_injective (v : α → E)
    (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent) {B : S.toSimpleGraph.Subgraph}
    (hB : IsBlock B) (hcentral : NoncontactCentral v hv S B) :
    letI : Fintype S := Fintype.ofFinite S
    Function.Injective (fun y : distanceNullspace (fun p : S => v p) =>
      fun p : B.verts => y.val p.val) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let w (p : S) := v p.val
  have hw (p q : S) (hpq : p ≠ q) : 1 ≤ ‖w p - w q‖ :=
    hv p.val q.val (fun h => hpq (Subtype.ext h))
  intro y z he
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ B.verts
  · exact congrFun he ⟨x, hx⟩
  · obtain ⟨u, hxu, hu, _, J, hxJ, _, hJ⟩ :=
      noncontact_central_block_exterior_subcritical v hv S hB hcentral hx
    obtain ⟨a, ha⟩ := distanceNullspace_deleted_component_solution w hw u J hJ
    let p : J := ⟨⟨x, hxu⟩, hxJ⟩
    exact (ha y.val y.property p).trans
      ((congrArg (fun t => t * a p) (congrFun he ⟨u, hu⟩)).trans
        (ha z.val z.property p).symm)

/-- A maximal block contains every ambient edge between its vertices. -/
theorem IsBlock.isInduced {V : Type*} {G : SimpleGraph V} {B : G.Subgraph}
    (hB : IsBlock B) : B.IsInduced := by
  let K := (⊤ : G.Subgraph).induce B.verts
  have hBK : B ≤ K :=
    ⟨le_rfl, fun {_ _} h => ⟨h.fst_mem, h.snd_mem, h.adj_sub⟩⟩
  have hK : K.Connected ∧ ∀ u ∈ K.verts, (K.induce (K.verts \ {u})).Preconnected := by
    refine ⟨hB.1.1.mono hBK rfl, fun u hu => ⟨(hB.1.2 u hu).coe.mono ?_⟩⟩
    intro a b hab
    exact ⟨hab.1, hab.2.1, hBK.2 hab.2.2⟩
  intro u hu v hv huv
  exact (hB.2 hK hBK).2 ⟨hu, hv, huv⟩

section Central

variable (v : α → E) (hv : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
  (S : (noncontactGraph v).ConnectedComponent) {B : S.toSimpleGraph.Subgraph}
  (hB : IsBlock B) (hcentral : NoncontactCentral v hv S B)

noncomputable local instance : Fintype S := Fintype.ofFinite S

include hv hB hcentral

/-- At a zero block coordinate, if all but one of its block neighbors have
zero coordinates, the remaining neighbor also has zero coordinate. -/
theorem noncontact_central_block_nullspace_zero_neighbor
    {y : S → ℝ} (hy : y ∈ distanceNullspace (fun p : S => v p))
    {p r : S} (hp : p ∈ B.verts) (hpr : S.toSimpleGraph.Adj p r)
    (hyp : y p = 0)
    (hknown : ∀ q ∈ B.verts, S.toSimpleGraph.Adj p q → q ≠ r → y q = 0) :
    y r = 0 := by
  classical
  let w (q : S) := v q.val
  have hw (a b : S) (hab : a ≠ b) : 1 ≤ ‖w a - w b‖ :=
    hv a.val b.val (fun h => hab (Subtype.ext h))
  have hout (q : S) (hq : q ∉ B.verts) (hpq : S.toSimpleGraph.Adj p q) : y q = 0 := by
    obtain ⟨u, hqu, _, _, J, hqJ, hdisj, hJ⟩ :=
      noncontact_central_block_exterior_subcritical v hv S hB hcentral hq
    have hpu : p = u := by
      by_contra hne
      have hm : (S.toSimpleGraph.induce {z | z ≠ u}).connectedComponentMk ⟨p, hne⟩ = J :=
        (ConnectedComponent.connectedComponentMk_eq_of_adj
          (G := S.toSimpleGraph.induce {z | z ≠ u})
          (v := ⟨p, hne⟩) (w := ⟨q, hqu⟩) hpq).trans hqJ
      exact hdisj ⟨⟨p, hne⟩, hm⟩ hp
    obtain ⟨a, ha⟩ := distanceNullspace_deleted_component_solution w hw u J hJ
    have hyu : y u = 0 := hpu ▸ hyp
    exact (ha y hy ⟨⟨q, hqu⟩, hqJ⟩).trans (by rw [hyu, zero_mul])
  have hrow := (mem_distanceNullspace_iff w y).mp hy p
  have hsum : ∑ q, distanceKernel w p q * y q = distanceKernel w p r * y r := by
    apply Finset.sum_eq_single r
    · intro q _ hqr
      by_cases hpq : S.toSimpleGraph.Adj p q
      · by_cases hq : q ∈ B.verts
        · rw [hknown q hq hpq hqr, mul_zero]
        · rw [hout q hq hpq, mul_zero]
      · by_cases he : p = q
        · subst q
          rw [hyp, mul_zero]
        · have hn : ¬ 1 < ‖w p - w q‖ := hpq
          have hunit := le_antisymm (le_of_not_gt hn) (hw p q he)
          simp [distanceKernel, hunit]
    · simp
  have hn : 1 < ‖w p - w r‖ := hpr
  have he : distanceKernel w p r ≠ 0 := by
    change 1 - ‖w p - w r‖ ^ 2 ≠ 0
    nlinarith [sq_nonneg (‖w p - w r‖ - 1)]
  rw [hsum] at hrow
  exact (mul_eq_zero.mp hrow).resolve_left he

private theorem centralBlock_finrank_le_of_determining_coordinates {n : ℕ}
    (b : Fin n → S)
    (hzero : ∀ y : distanceNullspace (fun p : S => v p),
      (∀ i, y.val (b i) = 0) → ∀ p ∈ B.verts, y.val p = 0) :
    finrank ℝ (distanceNullspace (fun p : S => v p)) ≤ n := by
  let K := distanceNullspace (fun p : S => v p)
  let f := (LinearMap.funLeft ℝ ℝ b).domRestrict K
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    apply noncontact_central_block_nullspace_restrict_injective v hv S hB hcentral
    funext p
    exact hzero y (congrFun hy) p.val p.property
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hf

/-- If the central block is an edge, its nullspace on the full component
has dimension at most one. -/
theorem noncontact_central_block_edge_nullity_le
    {a b : S} (ha : a ∈ B.verts) (hab : S.toSimpleGraph.Adj a b)
    (hverts : ∀ q ∈ B.verts, q = a ∨ q = b) :
    finrank ℝ (distanceNullspace (fun p : S => v p)) ≤ 1 := by
  apply centralBlock_finrank_le_of_determining_coordinates v hv S hB hcentral
    (fun _ : Fin 1 => a)
  intro y hy q hq
  have hya := hy 0
  rcases hverts q hq with rfl | rfl
  · exact hya
  · exact noncontact_central_block_nullspace_zero_neighbor v hv S hB hcentral
      y.property ha hab hya (fun z hz _ hzb => by
        rcases hverts z hz with rfl | rfl
        · exact hya
        · exact (hzb rfl).elim)

/-- Lemma 8(b), edge case. -/
theorem noncontact_central_block_edge_affineRelation_finrank_le
    (hS : 1 < (noncontactComponentMaxEigenvalue v hv S).val)
    {a b : S} (ha : a ∈ B.verts) (hab : S.toSimpleGraph.Adj a b)
    (hverts : ∀ q ∈ B.verts, q = a ∨ q = b) :
    finrank ℝ (LinearMap.ker (affineRelationMap v)) ≤ 2 :=
  (affineRelation_finrank_le_of_supercritical_component v hv S hS).trans
    (Nat.add_le_add_right
      (noncontact_central_block_edge_nullity_le v hv S hB hcentral ha hab hverts) 1)

/-- If the central block is a cycle, two consecutive
coordinates determine any null vector on the full component. -/
theorem noncontact_central_block_cycle_nullity_le {n : ℕ}
    (e : cycleGraph (n + 3) ≃g B.coe) :
    finrank ℝ (distanceNullspace (fun p : S => v p)) ≤ 2 := by
  apply centralBlock_finrank_le_of_determining_coordinates v hv S hB hcentral
    (fun i : Fin 2 => (e ⟨i.val, by have := i.isLt; omega⟩).val)
  intro y hy p hp
  have hz (k : ℕ) (hk : k < n + 3) : y.val (e ⟨k, hk⟩).val = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hsmall : k < 2
      · exact hy ⟨k, hsmall⟩
      · let i : Fin (n + 3) := ⟨k - 1, by omega⟩
        let j : Fin (n + 3) := ⟨k - 2, by omega⟩
        let r : Fin (n + 3) := ⟨k, hk⟩
        have hnext : i + 1 = r := by
          apply Fin.ext
          simp [i, r, Fin.val_add, Nat.mod_eq_of_lt (show k - 1 + 1 < n + 3 by omega)]
          omega
        have hprev : i - 1 = j := by
          have hle : (1 : Fin (n + 3)) ≤ i := by
            change 1 ≤ k - 1
            omega
          apply Fin.ext
          simp [i, j, Fin.sub_val_of_le hle]
          omega
        have hadj : (cycleGraph (n + 3)).Adj i r := by
          change r ∈ (cycleGraph (n + 3)).neighborSet i
          rw [cycleGraph_neighborSet, hnext]
          simp
        have hpr : S.toSimpleGraph.Adj (e i).val (e r).val := B.adj_sub (e.map_adj_iff.mpr hadj)
        apply noncontact_central_block_nullspace_zero_neighbor v hv S hB hcentral
          y.property (e i).property hpr (ih (k - 1) (by omega) i.isLt)
        intro q hq hiq hqr
        obtain ⟨l, hl⟩ := e.surjective (⟨q, hq⟩ : B.verts)
        have hlAdj : l ∈ (cycleGraph (n + 3)).neighborSet i :=
          e.map_adj_iff.mp (show B.coe.Adj (e i) (e l)
            from hl ▸ hB.isInduced (e i).property hq hiq)
        rw [cycleGraph_neighborSet, hprev, hnext, Set.mem_insert_iff, Set.mem_singleton_iff]
          at hlAdj
        rcases hlAdj with rfl | rfl
        · exact (congrArg (fun z : B.verts => y.val z.val) hl).symm.trans
            (ih (k - 2) (by omega) j.isLt)
        · exact (hqr (congrArg Subtype.val hl).symm).elim
  obtain ⟨i, hi⟩ := e.surjective (⟨p, hp⟩ : B.verts)
  exact (congrArg (fun z : B.verts => y.val z.val) hi).symm.trans (hz i.val i.isLt)

/-- Lemma 8(b), cycle case. -/
theorem noncontact_central_block_cycle_affineRelation_finrank_le
    (hS : 1 < (noncontactComponentMaxEigenvalue v hv S).val) {n : ℕ}
    (e : cycleGraph (n + 3) ≃g B.coe) :
    finrank ℝ (LinearMap.ker (affineRelationMap v)) ≤ 3 :=
  (affineRelation_finrank_le_of_supercritical_component v hv S hS).trans
    (Nat.add_le_add_right
      (noncontact_central_block_cycle_nullity_le v hv S hB hcentral e) 1)

end Central

end Erdos1084

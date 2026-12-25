module

public import Erdos1084.BlockConsequences

@[expose] public section

/-! The sigma-indexed block hypotheses for components of the noncontact graph. -/
namespace Erdos1084

open scoped Finset
open Module (finrank)

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Edges join points whose distance is strictly greater than one. -/
def noncontactGraph (v : α → E) : SimpleGraph α where
  Adj p q := 1 < ‖v p - v q‖
  symm := by
    constructor
    intro p q hpq
    simpa only [norm_sub_rev (v q) (v p)] using hpq
  loopless := by
    constructor
    intro p hp
    change 1 < ‖v p - v p‖ at hp
    rw [sub_self, norm_zero] at hp
    exact (not_lt_of_ge (by norm_num : (0 : ℝ) ≤ 1)) hp

/-- The components of the noncontact graph satisfy the block hypotheses of Lemma 2. -/
theorem noncontactGraph_component_blocks (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖) :
    UnitCrossDistances (fun (c : (noncontactGraph v).ConnectedComponent) (p : c) => v p) ∧
      (∀ (c : (noncontactGraph v).ConnectedComponent) (p q : c),
        p ≠ q → 1 ≤ ‖v p - v q‖) ∧
      ∀ c : (noncontactGraph v).ConnectedComponent,
        PositiveConnected (noncontactMatrix (fun p : c => v p)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij p q
    have hp : (noncontactGraph v).connectedComponentMk p = i := p.property
    have hq : (noncontactGraph v).connectedComponentMk q = j := q.property
    have hpq : (p : α) ≠ q := by
      intro heq
      exact hij (hp.symm.trans ((congrArg (noncontactGraph v).connectedComponentMk heq).trans hq))
    have hnot : ¬ (noncontactGraph v).Adj (p : α) (q : α) := by
      intro hadj
      have hsame := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        (G := noncontactGraph v) (v := (p : α)) (w := (q : α)) hadj
      exact hij (hp.symm.trans (hsame.trans hq))
    have hnot' : ¬ 1 < ‖v p - v q‖ := hnot
    exact le_antisymm (le_of_not_gt hnot') (hsep p q hpq)
  · intro c p q hpq
    exact hsep p q (fun h => hpq (Subtype.ext h))
  · intro c p q
    have hreach := c.connected_toSimpleGraph.preconnected p q
    have hrel : c.toSimpleGraph.Adj ≤ (fun a b => 0 < noncontactMatrix (fun x : c => v x) a b) := by
      intro a b hab
      change 1 < ‖v a - v b‖ at hab
      have habne : a ≠ b := by
        intro heq
        subst b
        rw [sub_self, norm_zero] at hab
        exact (not_lt_of_ge (by norm_num : (0 : ℝ) ≤ 1)) hab
      change 0 < noncontactMatrix (fun x : c => v x) a b
      simp only [noncontactMatrix, if_neg habne]
      nlinarith [sq_nonneg (‖v a - v b‖ - 1)]
    exact Relation.ReflTransGen.mono hrel p q
      ((c.toSimpleGraph.reachable_iff_reflTransGen p q).mp hreach)

/-- At `2d + 3` points, a connected component of the noncontact graph has a
maximal eigenvalue strictly greater than one. -/
theorem exists_supercritical_component_of_card_eq_two_mul_add_three
    [Fintype α] [FiniteDimensional ℝ E] (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hcard : Fintype.card α = 2 * finrank ℝ E + 3) :
    ∃ (c : (noncontactGraph v).ConnectedComponent) (lam : ℝ) (y : c → ℝ),
      letI : Fintype c := Fintype.ofFinite c
      1 < lam ∧ (∀ p, 0 < y p) ∧ RowEigen (noncontactMatrix (fun p : c => v p)) y lam ∧
        ∀ x : c → ℝ, matrixQuadratic (noncontactMatrix (fun p : c => v p)) x ≤
          lam * (∑ p, x p ^ 2) := by
  classical
  let G := noncontactGraph v
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite c
  letI (c : G.ConnectedComponent) : Nonempty c := c.connected_toSimpleGraph.nonempty
  let points (c : G.ConnectedComponent) (p : c) := v p
  obtain ⟨hcross, hblockSep, hcon⟩ := noncontactGraph_component_blocks v hsep
  choose lam y hy he hbound using fun c : G.ConnectedComponent =>
    noncontactMatrix_maximal_eigen_rayleigh (points c) (hblockSep c) (hcon c)
  have hsize : Fintype.card (Σ c : G.ConnectedComponent, c) = 2 * finrank ℝ E + 3 :=
    (Fintype.card_congr G.verticesEquivSigmaConnectedComponent.symm).trans hcard
  obtain ⟨c, hc⟩ := exists_supercritical_block_of_card_eq_two_mul_add_three
    points hcross hblockSep hcon lam y hy he hbound hsize
  exact ⟨c, lam c, y c, hc, hy c, he c, hbound c⟩

end Erdos1084

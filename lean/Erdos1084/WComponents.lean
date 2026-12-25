module

public import Erdos1084.CountingComponents
public import Erdos1084.WCircumcenter

@[expose] public section

/-! Lemma `w` for the complement of a supercritical noncontact component. -/
namespace Erdos1084

open scoped Finset
open Module (finrank)

variable {α E : Type*} [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The points outside a supercritical noncontact component are affinely independent. -/
theorem affineIndependent_outside_supercritical_component (v : α → E)
    (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (S : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val) :
    AffineIndependent ℝ (fun p : {p : α // (noncontactGraph v).connectedComponentMk p ≠ S} =>
      v p.val) := by
  classical
  let W := {p : α // (noncontactGraph v).connectedComponentMk p ≠ S}
  let : Fintype W := Fintype.ofFinite W
  let u : W ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let points : W → E := v ∘ u
  have hsepW (p q : W) (hpq : p ≠ q) : 1 ≤ ‖points p - points q‖ :=
    hsep (u p) (u q) (fun h => hpq (u.injective h))
  have hsub (K : (noncontactGraph points).ConnectedComponent) :
      (noncontactComponentMaxEigenvalue points hsepW K).val < 1 := by
    obtain ⟨p⟩ := K.connected_toSimpleGraph.nonempty
    exact (noncontact_restricted_component_maxEigenvalue_le v u hsep hsepW K p).trans_lt
      (noncontact_component_subcritical_of_ne_supercritical v hsep S _ p.val.property hsuper)
  have hdim := affineRelation_finrank_of_no_supercritical_component points hsepW
    (fun K => (hsub K).le)
  have hzero : finrank ℝ (LinearMap.ker (affineRelationMap points)) = 0 := by
    simpa [fun K => (hsub K).ne] using hdim
  have hker : LinearMap.ker (affineRelationMap points) = ⊥ :=
    Submodule.finrank_eq_zero.mp hzero
  change AffineIndependent ℝ points
  apply (affineIndependent_iff_of_fintype ℝ points).mpr
  intro x hsum hcomb p
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at hcomb
  have hx : x ∈ LinearMap.ker (affineRelationMap points) := by
    rw [LinearMap.mem_ker, affineRelationMap_apply, hsum, hcomb]
    rfl
  rw [hker, Submodule.mem_bot] at hx
  exact congrFun hx p

/-- Lemma `w` of the manuscript for a unit-separated configuration of `2d + 3` points. -/
theorem three_mul_w_le_two_mul_d_of_supercritical_component [FiniteDimensional ℝ E]
    (v : α → E) (hsep : ∀ p q, p ≠ q → 1 ≤ ‖v p - v q‖)
    (hcard : Fintype.card α = 2 * finrank ℝ E + 3)
    (S : (noncontactGraph v).ConnectedComponent)
    (hsuper : 1 < (noncontactComponentMaxEigenvalue v hsep S).val) :
    let W := {p : α // (noncontactGraph v).connectedComponentMk p ≠ S}
    letI : Fintype W := Fintype.ofFinite W
    3 * Fintype.card W ≤ 2 * finrank ℝ E := by
  classical
  dsimp only
  let W := {p : α // (noncontactGraph v).connectedComponentMk p ≠ S}
  let : Fintype W := Fintype.ofFinite W
  let : Fintype S := Fintype.ofFinite S
  change 3 * Fintype.card W ≤ 2 * finrank ℝ E
  by_cases hW : Nonempty W
  · let : Nonempty W := hW
    obtain ⟨hcross, hblockSep, _⟩ := noncontactGraph_component_blocks v hsep
    have hS : ∃ p q : S, v p ≠ v q := by
      by_contra! hS
      obtain ⟨p⟩ := S.connected_toSimpleGraph.nonempty
      obtain ⟨y, hy, he, _⟩ := (noncontactComponentMaxEigenvalue v hsep S).property
      have hzero (q : S) : noncontactMatrix (fun r : S => v r) p q = 0 := by
        have hpq : p = q := by
          by_contra hne
          have h := hblockSep S p q hne
          rw [hS p q, sub_self, norm_zero] at h
          norm_num at h
        simp [noncontactMatrix, hpq]
      have hp := he p
      simp only [hzero, zero_mul, Finset.sum_const_zero] at hp
      exact (mul_pos (zero_lt_one.trans hsuper) (hy p)).ne' hp.symm
    have hsplit : Fintype.card (S ⊕ W) = Fintype.card α :=
      Fintype.card_congr (Equiv.sumCompl fun p => (noncontactGraph v).connectedComponentMk p = S)
    rw [Fintype.card_sum] at hsplit
    exact three_mul_w_le_two_mul_d_of_unit_cross_distances
      (fun p : W => v p.val) (fun p : S => v p.val)
      (affineIndependent_outside_supercritical_component v hsep S hsuper) hS
      (fun p q => hcross _ S p.property ⟨p.val, rfl⟩ q)
      (fun p q h => hsep p.val q.val (fun hpq => h (Subtype.ext hpq)))
      (hblockSep S) (by omega)
  · let : IsEmpty W := not_nonempty_iff.mp hW
    simp

end Erdos1084

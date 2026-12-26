/-
Adapted from Formal Conjectures, copyright 2025 The Formal Conjectures Authors
(Euclidean.lean, Metric.lean, 1084.lean) and copyright 2026 The Formal Conjectures
Authors (MetricSeparated.lean). Licensed under Apache-2.0. See LICENSE-APACHE-2.0
and the repository NOTICE.
-/
module

public import Solution

/-!
The notation and definition bodies below are from Formal Conjectures at
`685248b9d6c7d694d8f07fa39723ebd7d4c32768`. The declarations live in a local
namespace so the comparison builds with the audited Mathlib pin. See `README-PALOMAR.md`.
-/

@[expose] public section

namespace PalomarErdos1084.FormalConjecturesSnapshot

open scoped ENNReal Finset

-- FormalConjecturesForMathlib/Geometry/Euclidean.lean
local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

-- FormalConjecturesForMathlib/Topology/MetricSpace/MetricSeparated.lean
namespace Metric

def IsSeparated' {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0∞) (s : Set X) : Prop :=
  s.Pairwise (ε ≤ edist · ·)

end Metric

-- FormalConjecturesForMathlib/Geometry/Metric.lean
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

open PalomarErdos1084.FormalConjecturesSnapshot.Metric

-- FormalConjectures/ErdosProblems/1084.lean
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ d))), unitDistNum s

/-- At threshold one, the upstream extended-distance predicate is finite-set separation. -/
theorem separated_iff (d : ℕ) (s : Finset (ℝ^ d)) :
    PalomarErdos1084.Separated s ↔ IsSeparated' 1 (s : Set (ℝ^ d)) := by
  change (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ dist x y) ↔
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ edist x y)
  have threshold (x y : ℝ^ d) : 1 ≤ edist x y ↔ 1 ≤ dist x y := by
    rw [edist_dist, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  simp only [threshold]

/-- The upstream unit-distance count and candidate contact count have the same finite filter. -/
theorem contactNum_eq (d : ℕ) (s : Finset (ℝ^ d)) : PalomarErdos1084.contactNum s = unitDistNum s := by
  rfl

/-- The candidate supremum agrees with the snapshot expression in every dimension and size. -/
theorem f_eq (d n : ℕ) : PalomarErdos1084.f d n = f d n := by
  unfold PalomarErdos1084.f f
  refine iSup_congr fun s => iSup_congr fun _ => ?_
  exact iSup_congr_Prop (separated_iff d s) fun _ => contactNum_eq d s

/-- The audited contact count also agrees with the upstream unit-distance count. -/
theorem audited_contactNum_eq (d : ℕ) (s : Finset (ℝ^ d)) :
    Erdos1084.contactNum s = unitDistNum s := contactNum_eq d s

/-- The audited separation predicate also agrees with the upstream predicate at threshold one. -/
theorem audited_separated_iff (d : ℕ) (s : Finset (ℝ^ d)) :
    Erdos1084.Separated s ↔ IsSeparated' 1 (s : Set (ℝ^ d)) := separated_iff d s

/-- The audited supremum also agrees with the snapshot expression in every dimension and size. -/
theorem audited_f_eq (d n : ℕ) : Erdos1084.f d n = f d n := f_eq d n

end PalomarErdos1084.FormalConjecturesSnapshot

module

public import Mathlib

@[expose] public section

/-! Precise proposed theorem interfaces for Theorem 1 of the paper.
These are definitions of proof obligations, NOT theorems or claims of verification. -/
namespace Erdos1084

open scoped EuclideanGeometry
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Separated (s : Finset (Point d)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ dist x y

-- Definition of `unitDistNum` adapted from Formal Conjectures (Apache-2.0):
-- https://github.com/google-deepmind/formal-conjectures/blob/15bd5c6c7ce128f62e04c2862108ca4358e4c0e3/FormalConjecturesForMathlib/Geometry/Metric.lean
-- Copyright 2025 The Formal Conjectures Authors.
open Classical in
noncomputable def contactNum (s : Finset (Point d)) : ℕ :=
  (s.sym2.filter (fun p => dist p.out.1 p.out.2 = 1)).card

open Classical in
noncomputable def noncontactNum (s : Finset (Point d)) : ℕ :=
  (s.sym2.filter (fun p => 1 < dist p.out.1 p.out.2)).card

/-- The maximum is phrased using exactly the separated finite point sets in the paper. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (Point d)) (_ : s.card = n) (_ : Separated s), contactNum s

/-- D is exceptional exactly when D=4m(m+1) for a natural m. -/
def Exceptional (d : ℕ) : Prop := ∃ m : ℕ, d = 4*m*(m+1)

open Classical in
noncomputable def expectedContacts (d : ℕ) : ℕ :=
  2*d*d+d + (if Exceptional d then 3 else 1)

/-- A cross-polytope of edge 1 has all signed orthonormal basis vectors, scaled by 1/√2,
and translated by a common center. -/
def ContainsCrossPolytope (d : ℕ) (s : Finset (Point d)) : Prop :=
  ∃ (c : Point d) (v : Fin d → Point d), Orthonormal ℝ v ∧
    ∀ i, c + (1 / Real.sqrt 2 : ℝ) • v i ∈ s ∧
      c - (1 / Real.sqrt 2 : ℝ) • v i ∈ s

/-- Theorem 1(i), pending geometric formalization. -/
def structuralGoal : Prop :=
  ∀ (d : ℕ) (s : Finset (Point d)), 10 ≤ d → s.card = 2*d+3 → Separated s →
    noncontactNum s ≤ 4*d+2 → ContainsCrossPolytope d s

/-- Theorem 1(ii), pending full formalization. -/
def equalityGoal : Prop := ∀ d : ℕ, 10 ≤ d → f d (2*d+3) = expectedContacts d

/-- Theorem 1(iii), pending construction formalization. -/
def lowerGoal : Prop := ∀ d : ℕ, 5 ≤ d → expectedContacts d ≤ f d (2*d+3)

end Erdos1084

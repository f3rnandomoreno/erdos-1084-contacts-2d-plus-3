module

public import Mathlib

/-!
# Contacts among `2d + 3` unit-separated points

The three statements are Theorem 1 of Fernando Moreno Ruiz's manuscript
*Contacts among 2d+3 separated points in R^d*. The extremal function counts
unordered pairs at distance one in a finite set with pairwise distances at
least one. The statements concern `n = 2d + 3`. The fixed-dimension asymptotic
question in Erdős Problem 1084 remains open.
-/

@[expose] public section

namespace PalomarErdos1084

variable {d : ℕ}

/-- Euclidean `d`-space with its Euclidean metric. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Every pair of distinct points of `s` has distance at least one. -/
def Separated (s : Finset (Point d)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ dist x y

-- Adapted from Formal Conjectures, copyright 2025 The Formal Conjectures Authors.
-- Licensed under Apache-2.0. See LICENSE-APACHE-2.0 and the repository NOTICE.
open Classical in
/-- The number of unordered pairs of points of `s` at distance exactly one. -/
noncomputable def contactNum (s : Finset (Point d)) : ℕ :=
  (s.sym2.filter (fun p => dist p.out.1 p.out.2 = 1)).card

open Classical in
/-- The number of unordered pairs of points of `s` at distance strictly greater than one. -/
noncomputable def noncontactNum (s : Finset (Point d)) : ℕ :=
  (s.sym2.filter (fun p => 1 < dist p.out.1 p.out.2)).card

/-- The supremum of the contact counts over all unit-separated sets of `n` points in
Euclidean `d`-space. Every count is bounded by the number of unordered pairs of distinct points. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (Point d)) (_ : s.card = n) (_ : Separated s), contactNum s

/-- The dimension `d` has the exceptional form `4m(m+1)` for a natural number `m`. -/
def Exceptional (d : ℕ) : Prop := ∃ m : ℕ, d = 4 * m * (m + 1)

open Classical in
/-- The contact count asserted in Theorem 1(ii) and used as a lower bound in (iii). -/
noncomputable def expectedContacts (d : ℕ) : ℕ :=
  2 * d * d + d + (if Exceptional d then 3 else 1)

/-- The set contains both signed vertices on each of `d` orthonormal axes, at radius `1/√2`
from a common center. These are the vertices of a regular cross-polytope of edge length one. -/
def ContainsCrossPolytope (d : ℕ) (s : Finset (Point d)) : Prop :=
  ∃ (c : Point d) (v : Fin d → Point d), Orthonormal ℝ v ∧
    ∀ i, c + (1 / Real.sqrt 2 : ℝ) • v i ∈ s ∧
      c - (1 / Real.sqrt 2 : ℝ) • v i ∈ s

/-- Theorem 1(i). In dimension at least ten, a unit-separated set of `2d + 3` points with at
most `4d + 2` pairs at distance greater than one contains a regular cross-polytope of edge one. -/
theorem theorem1_i (d : ℕ) (s : Finset (Point d)) (hd : 10 ≤ d)
    (hcard : s.card = 2 * d + 3) (hsep : Separated s)
    (hnoncontact : noncontactNum s ≤ 4 * d + 2) : ContainsCrossPolytope d s := by
  sorry

/-- Theorem 1(ii). For `d ≥ 10`, the maximum contact count at `2d + 3` points is `2d² + d + 3`
in exceptional dimensions and `2d² + d + 1` in every other dimension. -/
theorem theorem1_ii (d : ℕ) (hd : 10 ≤ d) : f d (2 * d + 3) = expectedContacts d := by
  sorry

/-- Theorem 1(iii). For `d ≥ 5`, the same two counts are lower bounds at `2d + 3` points. -/
theorem theorem1_iii (d : ℕ) (hd : 5 ≤ d) : expectedContacts d ≤ f d (2 * d + 3) := by
  sorry

end PalomarErdos1084

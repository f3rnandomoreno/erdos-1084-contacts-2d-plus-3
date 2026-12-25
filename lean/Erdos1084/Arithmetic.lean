module

public import Mathlib

@[expose] public section

/-! Arithmetic certificates for Section 7 of the published Erdős #1084 manuscript.
The geometric reduction is a distinct, not-yet-formalized part of the proof. -/
namespace Erdos1084

/-- Integer ceiling recurrence of `bounds.py`, truncated only when c ≤ 0. Fuel bounds the
number of iterations and reports fuel exhaustion as an extra step. -/
def stepsFuel : ℕ → ℤ → ℤ → ℕ
  | 0, c, _ => if c ≤ 0 then 0 else 1
  | fuel + 1, c, b =>
    if c ≤ 0 then 0 else
      if b ≤ 0 then fuel + 2 else
        1 + stepsFuel fuel (c - 1 - (2*c+b-1)/b) (b-1)

/-- The recurrence starts with c=2d+w−1 and b=2d+3−w. -/
def T (d w : ℕ) : ℕ :=
  stepsFuel (2*d+w) ((2 : ℤ)*d+w-1) ((2 : ℤ)*d+3-w)

/-- Equation (G) of the paper, without the maximum correction. -/
def baseG (d w i : ℤ) : ℤ := (i-1)*(d+3-i)+(2*d+3-i-w)

/-- Equation (G) of the paper, including the integer correction. -/
def G (d w i : ℤ) : ℤ := baseG d w i + max 0 (i+w-d-1)

-- The bounded check replaces the only finite computation used in Theorem 1(i).
-- Finite quantification is evaluated by Lean's ordinary proof-producing decide, not native_decide.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finite_steps_table :
    ∀ d : Fin 12, ∀ w : Fin 15,
      3 * w.val ≤ 2 * (10 + d.val) → T (10 + d.val) w.val ≤ (10 + d.val) - 2 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finite_edges_table :
    ∀ d : Fin 12, ∀ w : Fin 15, ∀ i : Fin 24,
      3 * w.val ≤ 2 * (10 + d.val) → 3 + w.val ≤ i.val →
      i.val ≤ T (10 + d.val) w.val + 1 → (w.val ≠ 0 ∨ i.val ≠ 3) →
      (4 : ℤ) * ((10 + d.val : ℕ) : ℤ) + 3 ≤ G ((10 + d.val : ℕ) : ℤ) w.val i.val := by
  decide

/-- The finite removal bound for every integer dimension in [10,21]. -/
theorem finite_steps (d w : ℕ) (hd₁ : 10 ≤ d) (hd₂ : d ≤ 21) (hw : 3*w ≤ 2*d) :
    T d w ≤ d-2 := by
  let df : Fin 12 := ⟨d-10, by omega⟩
  let wf : Fin 15 := ⟨w, by omega⟩
  have he : 10 + df.val = d := by dsimp [df]; omega
  have hh := finite_steps_table df wf
  simp only [wf, he] at hh
  exact hh hw

/-- The finite edge-count bound for all allowed triples, excluding the exceptional (0,3). -/
theorem finite_edges (d w i : ℕ) (hd₁ : 10 ≤ d) (hd₂ : d ≤ 21) (hw : 3*w ≤ 2*d)
    (hi₁ : 3+w ≤ i) (hi₂ : i ≤ T d w+1) (hne : w ≠ 0 ∨ i ≠ 3) :
    (4 : ℤ) * d + 3 ≤ G d w i := by
  have hT := finite_steps d w hd₁ hd₂ hw
  let df : Fin 12 := ⟨d-10, by omega⟩
  let wf : Fin 15 := ⟨w, by omega⟩
  let inf : Fin 24 := ⟨i, by omega⟩
  have he : 10 + df.val = d := by dsimp [df]; omega
  have hh := finite_edges_table df wf inf
  simp only [wf, inf, he] at hh
  exact hh hw hi₁ hi₂ hne

/-- Concavity of G without its nonnegative correction. -/
lemma baseG_concave (d w a i b : ℤ) (ha : a ≤ i) (hb : i ≤ b) :
    min (baseG d w a) (baseG d w b) ≤ baseG d w i := by
  by_cases h : i+a ≤ d+3
  · have hmul := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)
    have hfa : baseG d w a ≤ baseG d w i := by unfold baseG; nlinarith
    exact le_trans (min_le_left _ _) hfa
  · have hs : d+3 ≤ i+b := by omega
    have hmul := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hs)
    have hfb : baseG d w b ≤ baseG d w i := by unfold baseG; nlinarith
    exact le_trans (min_le_right _ _) hfb

/-- The paper's large-dimension arithmetic edge-count condition, conditional on i ≤ d−1.
The independent proof of the removal bound T ≤ d−2 is still a separate objective. -/
theorem large_edges (d w i : ℤ) (hd : 22 ≤ d) (hw : 0 ≤ w) (hwd : 3*w ≤ 2*d)
    (hi₁ : 3+w ≤ i) (hi₂ : i ≤ d-1) (hne : w ≠ 0 ∨ i ≠ 3) : 4*d+3 ≤ G d w i := by
  have hdw : 8 ≤ d-w := by omega
  have hright : 4*d+3 ≤ baseG d w (d-1) := by unfold baseG; nlinarith
  let a : ℤ := if w=0 then 4 else 3+w
  have ha : a ≤ i := by dsimp [a]; split <;> omega
  have hleft : 4*d+3 ≤ baseG d w a := by
    dsimp [a]
    split
    · rename_i h; subst w; unfold baseG; nlinarith
    · rename_i h; have hw₁ : 1 ≤ w := by omega
      have hm : 0 ≤ (w-1)*(d-w-4) := mul_nonneg (by omega) (by omega)
      unfold baseG; nlinarith
  have hm := baseG_concave d w a i (d-1) ha hi₂
  have hbase := le_trans (le_min hleft hright) hm
  unfold G
  exact le_trans hbase (le_add_of_nonneg_right (le_max_left 0 _))

-- Negative controls: the check cannot simply return true for all dimensions.
example : T 9 2 = 8 := by decide
example : G 9 2 9 < 4*9+3 := by decide

end Erdos1084

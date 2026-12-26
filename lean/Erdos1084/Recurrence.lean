module

public import Erdos1084.Arithmetic

@[expose] public section

/-! A direct inductive potential bound for the removal recurrence in the paper.
We maintain -1 ≤ c ≤ 2b−2, b ≥ 1 and enough fuel. Positive c forces b ≥ 2.
The ceiling quotient is between 1 and c. When 2c > b the potential 3c+b drops
by ≥ 10; otherwise the universal two-units-per-step bound implies the target. -/
namespace Erdos1084

private lemma quotient_bounds (c b : ℤ) (hc : 0 < c) (hb : 2 ≤ b) :
    1 ≤ (2*c+b-1)/b ∧ (2*c+b-1)/b ≤ c := by
  have hb' : 0 < b := by omega
  constructor
  · apply (Int.le_ediv_iff_mul_le hb').2
    omega
  · apply (Int.ediv_le_iff_le_mul hb').2
    have hp : 0 ≤ c*(b-2) := mul_nonneg (by omega) (by omega)
    nlinarith

private lemma quotient_two (c b : ℤ) (hb : 0 < b) (h : b < 2*c) :
    2 ≤ (2*c+b-1)/b := by
  apply (Int.le_ediv_iff_mul_le hb).2
  omega

/-- The excess update in the removal recurrence is monotone in both bounds. -/
theorem recurrence_excess_mono {c b C B : ℤ} (hc : 0 ≤ c) (hb : 2 ≤ b)
    (hcC : c ≤ C) (hbB : b ≤ B) :
    c - 1 - (2*c+b-1)/b ≤ C - 1 - (2*C+B-1)/B := by
  have ceil_le {x k q : ℤ} (hk : 0 < k) :
      (x+k-1)/k ≤ q ↔ x ≤ q*k := by
    rw [Int.ediv_le_iff_le_mul hk]
    omega
  let q := (2*c+b-1)/b
  have hq : 2*c ≤ q*b := (ceil_le (by omega : 0 < b)).1 le_rfl
  have hqnonneg : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
  have hgrow : 0 ≤ (C-c)*(b-2) := mul_nonneg (by omega) (by omega)
  have hwide : 0 ≤ (q+(C-c))*(B-b) := mul_nonneg (by omega) (by omega)
  have hnew : (2*C+B-1)/B ≤ q+(C-c) := (ceil_le (by omega)).2 (by nlinarith)
  omega

/-- The two simultaneous bounds on the exact recurrence, without any phase-crossing assumption. -/
theorem steps_potential (fuel : ℕ) (c b : ℤ) (hc₁ : -1 ≤ c) (hb : 1 ≤ b)
    (hc₂ : c ≤ 2*b-2) (hf : c ≤ (fuel : ℤ)) :
    2 * (stepsFuel fuel c b : ℤ) ≤ c+1 ∧
      10 * (stepsFuel fuel c b : ℤ) ≤ 3*c+b+5 := by
  induction fuel generalizing c b with
  | zero =>
    have hz : c ≤ 0 := by omega
    simp only [stepsFuel, if_pos hz, Nat.cast_zero, mul_zero]
    constructor <;> omega
  | succ fuel ih =>
    by_cases hz : c ≤ 0
    · simp only [stepsFuel, if_pos hz, Nat.cast_zero, mul_zero]
      constructor <;> omega
    · have hpos : 0 < c := by omega
      have hb₂ : 2 ≤ b := by omega
      have hbn : ¬ b ≤ 0 := by omega
      obtain ⟨hq₁, hq₂⟩ := quotient_bounds c b hpos hb₂
      let q := (2*c+b-1)/b
      change 1 ≤ q at hq₁
      change q ≤ c at hq₂
      have hr : -1 ≤ c-1-q := by omega
      have hb' : 1 ≤ b-1 := by omega
      have hr₂ : c-1-q ≤ 2*(b-1)-2 := by omega
      have hf' : c-1-q ≤ (fuel : ℤ) := by omega
      obtain ⟨hstep, hpot⟩ := ih (c-1-q) (b-1) hr hb' hr₂ hf'
      have hrec : stepsFuel (fuel+1) c b = 1 + stepsFuel fuel (c-1-q) (b-1) := by
        simp [stepsFuel, hz, hbn, q]
      rw [hrec]
      push_cast
      constructor
      · omega
      · by_cases h : 2*c ≤ b
        · omega
        · have hq₃ : 2 ≤ q := quotient_two c b (by omega) (by omega)
          omega

/-- Lemma T of the manuscript: 10T ≤ 8d+2w+5. -/
theorem T_general (d w : ℕ) (hd : 3 ≤ d) (hw : 3*w ≤ 2*d) :
    10*T d w ≤ 8*d+2*w+5 := by
  have h := steps_potential (2*d+w) ((2 : ℤ)*d+w-1) ((2 : ℤ)*d+3-w)
    (by omega) (by omega) (by omega) (by omega)
  unfold T
  omega

/-- The required large-dimension removal step bound. -/
theorem T_large (d w : ℕ) (hd : 22 ≤ d) (hw : 3*w ≤ 2*d) : T d w ≤ d-2 := by
  have h := T_general d w (by omega) hw
  omega

end Erdos1084

module

public import Erdos1084.Statements

@[expose] public section

/-! Connected nonnegative matrices: propagation of zeros and simplicity of a
strictly positive eigenvector. The existence of a nonnegative maximizer for
symmetric matrices is a separate step. -/
namespace Erdos1084

open scoped Finset

variable {ι : Type*} [Fintype ι]

/-- Rowwise eigenvector equation for a real matrix. -/
def RowEigen (M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ) : Prop :=
  ∀ p, ∑ q, M p q * x q = lam * x p

/-- The positive-entry relation connects every ordered pair of indices. -/
def PositiveConnected (M : Matrix ι ι ℝ) : Prop :=
  ∀ p q, Relation.ReflTransGen (fun i j => 0 < M i j) p q

/-- A zero coordinate of a nonnegative eigenvector forces all coordinates to vanish
when the positive-entry graph is connected. -/
theorem nonnegative_eigen_zero (M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ)
    (hM : ∀ p q, 0 ≤ M p q) (hx : ∀ p, 0 ≤ x p) (hcon : PositiveConnected M)
    (he : RowEigen M x lam) (p : ι) (hp : x p = 0) : ∀ q, x q = 0 := by
  classical
  have hstep : ∀ a b, x a = 0 → 0 < M a b → x b = 0 := by
    intro a b ha hab
    have hs := he a
    rw [ha, mul_zero] at hs
    have hle : M a b * x b ≤ ∑ j, M a j * x j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hM a j) (hx j)) (Finset.mem_univ b)
    rw [hs] at hle
    have hz : M a b * x b = 0 := le_antisymm hle (mul_nonneg (hM a b) (hx b))
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hab)
  intro q
  have hpath := hcon p q
  induction hpath with
  | refl => exact hp
  | tail _ hab ih => exact hstep _ _ ih hab

/-- Every nonzero nonnegative eigenvector has all coordinates strictly positive. -/
theorem nonnegative_eigen_positive (M : Matrix ι ι ℝ) (x : ι → ℝ) (lam : ℝ)
    (hM : ∀ p q, 0 ≤ M p q) (hx : ∀ p, 0 ≤ x p) (hcon : PositiveConnected M)
    (he : RowEigen M x lam) (hne : ∃ q, x q ≠ 0) : ∀ p, 0 < x p := by
  intro p
  by_contra hn
  have hp : x p = 0 := le_antisymm (le_of_not_gt hn) (hx p)
  obtain ⟨q, hq⟩ := hne
  exact hq (nonnegative_eigen_zero M x lam hM hx hcon he p hp q)

/-- For a connected nonnegative matrix, all eigenvectors sharing the eigenvalue
of a positive vector are scalar multiples of that vector. -/
theorem positive_eigen_simple [Nonempty ι] (M : Matrix ι ι ℝ) (x y : ι → ℝ) (lam : ℝ)
    (hM : ∀ p q, 0 ≤ M p q) (hx : ∀ p, 0 < x p) (hcon : PositiveConnected M)
    (he : RowEigen M x lam) (hey : RowEigen M y lam) : ∃ t : ℝ, ∀ p, y p = t * x p := by
  classical
  obtain ⟨p, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun p => y p / x p) Finset.univ_nonempty
  let t := y p / x p
  let z : ι → ℝ := fun q => t * x q - y q
  have hz : ∀ q, 0 ≤ z q := by
    intro q
    have hq : y q / x q ≤ t := hm q (Finset.mem_univ q)
    have heq := (div_le_iff₀ (hx q)).mp hq
    change 0 ≤ t * x q - y q
    linarith
  have hp : z p = 0 := by
    dsimp [z,t]
    rw [div_mul_cancel₀ _ (ne_of_gt (hx p)), sub_self]
  have hez : RowEigen M z lam := by
    intro q
    have h : ∀ j, M q j * z j = t * (M q j * x j) - M q j * y j := by
      intro j
      dsimp [z]
      ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, ← Finset.mul_sum,
      he q, hey q]
    dsimp [z]
    ring
  refine ⟨t, fun q => ?_⟩
  have hq := nonnegative_eigen_zero M z lam hM hz hcon hez p hp q
  change t * x q - y q = 0 at hq
  linarith

end Erdos1084

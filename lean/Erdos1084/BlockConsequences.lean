module

public import Erdos1084.BlockAssembly

@[expose] public section

/-! Cardinality consequences of Lemma 2(b) for sigma-indexed blocks. -/
namespace Erdos1084

open scoped Finset
open Module (finrank)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonempty critical block has at least two points, since its diagonal is zero. -/
theorem critical_block_card_ge_two {α : Type*} [Fintype α] [Nonempty α]
    (v : α → E) (y : α → ℝ) (hy : ∀ p, 0 < y p)
    (he : RowEigen (noncontactMatrix v) y 1) : 2 ≤ Fintype.card α := by
  classical
  by_contra hcard
  letI : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨p⟩ := ‹Nonempty α›
  have hzero (q : α) : noncontactMatrix v p q = 0 := by
    have hpq : p = q := Subsingleton.elim _ _
    simp [noncontactMatrix, hpq]
  have hp := he p
  simp only [hzero, zero_mul, Finset.sum_const_zero, one_mul] at hp
  exact (hy p).ne' hp.symm

variable {κ : Type*} {ι : κ → Type*}
  [Fintype κ] [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)] [FiniteDimensional ℝ E]

open Classical in
/-- The two counting conclusions of Lemma 2(b), under either hypothesis in the paper. -/
theorem critical_block_count_of_no_super
    (v : (i : κ) → ι i → E) (hcross : UnitCrossDistances v)
    (hsep : ∀ i (p q : ι i), p ≠ q → 1 ≤ ‖v i p - v i q‖)
    (hcon : ∀ i, PositiveConnected (noncontactMatrix (v i)))
    (lam : κ → ℝ) (y : (i : κ) → ι i → ℝ)
    (hy : ∀ i p, 0 < y i p) (he : ∀ i, RowEigen (noncontactMatrix (v i)) (y i) (lam i))
    (hbound : ∀ i (x : ι i → ℝ), matrixQuadratic (noncontactMatrix (v i)) x ≤
      lam i * (∑ p, x p ^ 2)) (hle : ∀ i, lam i ≤ 1)
    (h : 0 < (Finset.univ.filter fun i => lam i = 1).card ∨
      finrank ℝ E + 2 ≤ Fintype.card (Sigma ι)) :
    Fintype.card (Sigma ι) - finrank ℝ E ≤ (Finset.univ.filter fun i => lam i = 1).card ∧
      0 < (Finset.univ.filter fun i => lam i = 1).card := by
  have hdim := affineRelation_dimension (Sigma.uncurry v)
  rw [affineRelation_sigma_finrank_of_no_super v hcross hsep hcon lam y hy he hbound hle] at hdim
  rcases h with ha | hn <;> omega

/-- A configuration of size `2d + 3` has a supercritical block among its maximal eigenvalues. -/
theorem exists_supercritical_block_of_card_eq_two_mul_add_three
    (v : (i : κ) → ι i → E) (hcross : UnitCrossDistances v)
    (hsep : ∀ i (p q : ι i), p ≠ q → 1 ≤ ‖v i p - v i q‖)
    (hcon : ∀ i, PositiveConnected (noncontactMatrix (v i)))
    (lam : κ → ℝ) (y : (i : κ) → ι i → ℝ)
    (hy : ∀ i p, 0 < y i p) (he : ∀ i, RowEigen (noncontactMatrix (v i)) (y i) (lam i))
    (hbound : ∀ i (x : ι i → ℝ), matrixQuadratic (noncontactMatrix (v i)) x ≤
      lam i * (∑ p, x p ^ 2))
    (hcard : Fintype.card (Sigma ι) = 2 * finrank ℝ E + 3) : ∃ i, 1 < lam i := by
  classical
  by_contra hsuper
  have hle (i : κ) : lam i ≤ 1 := le_of_not_gt (fun hi => hsuper ⟨i, hi⟩)
  let critical : Finset κ := Finset.univ.filter fun i => lam i = 1
  have hcount : Fintype.card (Sigma ι) - finrank ℝ E ≤ critical.card :=
    (critical_block_count_of_no_super v hcross hsep hcon lam y hy he hbound hle
      (Or.inr (by omega))).1
  have hpack : 2 * critical.card ≤ Fintype.card (Sigma ι) := by
    rw [Fintype.card_sigma]
    calc
      2 * critical.card = ∑ _i ∈ critical, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ critical, Fintype.card (ι i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hcrit : lam i = 1 := (Finset.mem_filter.mp hi).2
        exact critical_block_card_ge_two (v i) (y i) (hy i) (by simpa only [hcrit] using he i)
      _ ≤ ∑ i, Fintype.card (ι i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  omega

end Erdos1084

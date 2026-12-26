module

public import Erdos1084.UpperBound

@[expose] public section

/-! The exceptional lower-bound construction of Section 3. -/
namespace Erdos1084

open scoped BigOperators EuclideanGeometry

variable {d : ℕ}

/-- Pack `r` disjoint coordinate blocks of size `k` into `Fin d`. -/
theorem exists_disjoint_coordinate_blocks (r k : ℕ) (h : r * k ≤ d) :
    ∃ B : Fin r → Finset (Fin d),
      (∀ i, (B i).card = k) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) := by
  let e : Fin r × Fin k ↪ Fin d := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let coordinate (i : Fin r) : Fin k ↪ Fin d :=
    ⟨fun j => e (i, j), fun _ _ he => congrArg Prod.snd (e.injective he)⟩
  refine ⟨fun i => Finset.univ.map (coordinate i), fun i => by simp, ?_⟩
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨u, _, hu⟩ := Finset.mem_map.mp ha
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hb
  exact hij (congrArg Prod.fst (e.injective (hu.trans hv.symm)))

/-- The sign vector with negatives exactly on the given coordinates. -/
def signsWithNegatives (A : Finset (Fin d)) (i : Fin d) : Bool :=
  decide (i ∉ A)

/-- For disjoint negative sets, the differing coordinates are their union. -/
theorem hammingDist_signsWithNegatives_of_disjoint {A B : Finset (Fin d)}
    (hAB : Disjoint A B) :
    hammingDist (signsWithNegatives A) (signsWithNegatives B) = A.card + B.card := by
  classical
  have hdiff : (Finset.univ.filter fun i => signsWithNegatives A i ≠ signsWithNegatives B i) =
      A ∪ B := by
    ext i
    by_cases ha : i ∈ A
    · have hb := Finset.disjoint_left.mp hAB ha
      simp [signsWithNegatives, ha, hb]
    · by_cases hb : i ∈ B <;> simp [signsWithNegatives, ha, hb]
  rw [hammingDist, hdiff, Finset.card_union_of_disjoint hAB]

/-- Points separated from every vertex can be adjoined to the cross-polytope.
The contact tally records the mixed and extra-point counts separately. -/
theorem crossPolytope_union_tally (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (R : Finset (Point d)) (hR : Separated R)
    (hcross : ∀ x ∈ R, ∀ v ∈ crossPolytopeVertices o b, 1 ≤ dist x v) :
    let V := crossPolytopeVertices o b
    (V ∪ R).card = 2 * d + R.card ∧ Separated (V ∪ R) ∧
      contactNum (V ∪ R) =
        2 * d * (d - 1) + (∑ x ∈ R, crossPolytopeContactCount o b x) + contactNum R := by
  classical
  let V := crossPolytopeVertices o b
  have hdisj : Disjoint V R := Finset.disjoint_left.mpr (fun x hxV hxR => by
    have h := hcross x hxR x hxV
    rw [dist_self] at h
    exact (not_le_of_gt zero_lt_one) h)
  have hV := crossPolytopeVertices_separated o b
  refine ⟨by rw [Finset.card_union_of_disjoint hdisj, crossPolytopeVertices_card], ?_, ?_⟩
  · intro x hx y hy hne
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hV x hx y hy hne
    · rw [dist_comm]
      exact hcross y hy x hx
    · exact hcross x hx y hy
    · exact hR x hx y hy hne
  · rw [contactNum_union _ _ hdisj, crossPolytope_contactNum o b hV]
    rfl

private theorem contactNum_eq_choose_of_pairwise_unit_dist (R : Finset (Point d))
    (hunit : (R : Set (Point d)).Pairwise (fun x y => dist x y = 1)) :
    contactNum R = R.card.choose 2 := by
  classical
  have hsep : Separated R := fun _ hx _ hy hne => (hunit hx hy hne).ge
  have hn : noncontactNum R = 0 := by
    rw [noncontactNum, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hlt
    have hmem : s(p.out.1, p.out.2) ∈ R.sym2 := by rwa [Sym2.mk_fst_out_snd_out]
    obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hmem
    have hne : p.out.1 ≠ p.out.2 := by
      intro he
      rw [he, dist_self] at hlt
      exact (not_lt_of_ge zero_le_one) hlt
    rw [hunit hx hy hne] at hlt
    exact (lt_irrefl _ hlt)
  simpa only [hn, add_zero] using contactNum_add_noncontactNum R hsep

/-- A separated set of the given size witnesses a lower bound for `f`. -/
theorem contactNum_le_f (P : Finset (Point d)) {n : ℕ} (hcard : P.card = n)
    (hsep : Separated P) : contactNum P ≤ f d n := by
  have hbound (Q : Finset (Point d)) (hQ : Q.card = n) (hsepQ : Separated Q) :
      contactNum Q ≤ n.choose 2 := by
    rw [← hQ, ← contactNum_add_noncontactNum Q hsepQ]
    exact Nat.le_add_right _ _
  unfold f
  calc
    contactNum P ≤ ⨆ _ : Separated P, contactNum P :=
      le_ciSup ⟨n.choose 2, Set.forall_mem_range.mpr (hbound P hcard)⟩ hsep
    _ ≤ ⨆ (_ : P.card = n) (_ : Separated P), contactNum P :=
      le_ciSup ⟨n.choose 2, Set.forall_mem_range.mpr (fun h => ciSup_le' (hbound P h))⟩ hcard
    _ ≤ ⨆ (Q : Finset (Point d)) (_ : Q.card = n) (_ : Separated Q), contactNum Q :=
      le_ciSup ⟨n.choose 2, Set.forall_mem_range.mpr (fun Q =>
        ciSup_le' (fun h => ciSup_le' (hbound Q h)))⟩ P

/-- The cross-polytope and three sign points with disjoint negative blocks attain the
exceptional contact count. -/
theorem exists_exceptional_configuration (d : ℕ) (hd : 5 ≤ d) (he : Exceptional d) :
    ∃ P : Finset (Point d), P.card = 2 * d + 3 ∧ Separated P ∧
      contactNum P = 2 * d * d + d + 3 := by
  classical
  obtain ⟨m, hm⟩ := he
  have hmpos : 1 ≤ m := by
    by_contra! h
    have hz : m = 0 := by omega
    simp [hz] at hm
    omega
  have hdpos : 0 < d := by
    rw [hm]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hmpos) (Nat.succ_pos m)
  have hcapacity : 3 * m ^ 2 ≤ d := by
    rw [hm]
    nlinarith
  obtain ⟨B, hBcard, hBdisj⟩ := exists_disjoint_coordinate_blocks 3 (m ^ 2) hcapacity
  let o : Point d := 0
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let s (i : Fin 3) := signsWithNegatives (B i)
  let z (i : Fin 3) := signPoint o b (s i)
  have hHamming {i j : Fin 3} (hij : i ≠ j) : hammingDist (s i) (s j) = 2 * m ^ 2 := by
    dsimp [s]
    rw [hammingDist_signsWithNegatives_of_disjoint (hBdisj hij), hBcard, hBcard, two_mul]
  have hpair : Pairwise (fun i j => dist (z i) (z j) = 1) := by
    intro i j hij
    apply (signPoint_dist_eq_one_iff hdpos o b (s i) (s j)).mpr
    rw [hHamming hij]
    exact (contactThreshold_eq_natCast_iff d _).mpr ⟨m, hm, rfl⟩
  have hzinj : Function.Injective z := by
    intro i j heq
    by_contra hij
    simpa [heq] using hpair hij
  let R := Finset.univ.image z
  have hRcard : R.card = 3 := by
    rw [Finset.card_image_of_injective _ hzinj]
    simp
  have hRunit : (R : Set (Point d)).Pairwise (fun x y => dist x y = 1) := by
    intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hpair (fun h => hne (congrArg z h))
  have hRsep : Separated R := fun _ hx _ hy hne => (hRunit hx hy hne).ge
  have hcross (x : Point d) (hx : x ∈ R) :
      ∀ v ∈ crossPolytopeVertices o b, 1 ≤ dist x v := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact signPoint_separated hdpos o b (s i)
  have hfull (x : Point d) (hx : x ∈ R) : crossPolytopeContactCount o b x = d := by
    apply (crossPolytope_contact_classification hdpos o b x (hcross x hx)).2.mpr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨s i, rfl⟩
  have hRcontacts : contactNum R = 3 := by
    rw [contactNum_eq_choose_of_pairwise_unit_dist R hRunit, hRcard]
    decide
  obtain ⟨hcard, hsep, htotal⟩ := crossPolytope_union_tally o b R hRsep hcross
  refine ⟨crossPolytopeVertices o b ∪ R, hcard.trans (by rw [hRcard]), hsep, ?_⟩
  rw [htotal, Finset.sum_const_nat hfull, hRcard, hRcontacts, Nat.mul_sub_left_distrib, mul_one]
  have hle : 2 * d ≤ 2 * d * d := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2 * d) (show 1 ≤ d from hdpos)
  omega

/-- The exceptional case of Theorem 1(iii), with the dimension hypothesis of `lowerGoal`. -/
theorem theorem1_iii_exceptional (d : ℕ) (hd : 5 ≤ d) (he : Exceptional d) :
    expectedContacts d ≤ f d (2 * d + 3) := by
  obtain ⟨P, hcard, hsep, hcontacts⟩ := exists_exceptional_configuration d hd he
  rw [expectedContacts, ite_eq_left he, ← hcontacts]
  exact contactNum_le_f P hcard hsep

end Erdos1084

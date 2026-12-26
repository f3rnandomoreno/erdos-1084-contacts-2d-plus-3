/- Authors: Sol High -/
module

public import Erdos1084.CrossPolytope
public import Erdos1084.CrossPolytopeContacts

@[expose] public section

/-! The contact tally and the upper bound in Theorem 1(ii). -/
namespace Erdos1084

open scoped BigOperators EuclideanGeometry

variable {d : ℕ}

private theorem pair_dist (x y : Point d) :
    dist s(x, y).out.1 s(x, y).out.2 = dist x y := by
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(x, y)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, dist_comm]

/-- Every distinct unordered pair in a separated set is a contact or a noncontact. -/
theorem contactNum_add_noncontactNum (P : Finset (Point d)) (hsep : Separated P) :
    contactNum P + noncontactNum P = P.card.choose 2 := by
  classical
  let C := P.sym2.filter (fun p => dist p.out.1 p.out.2 = 1)
  let N := P.sym2.filter (fun p => 1 < dist p.out.1 p.out.2)
  have hdisj : Disjoint C N :=
    Finset.disjoint_filter.mpr (fun _ _ h => by rw [h]; exact lt_irrefl _)
  have hcover : C ∪ N = P.offDiag.image Sym2.mk.uncurry := by
    ext p
    induction p using Sym2.ind with
    | h x y =>
      have hoff : s(x, y) ∈ P.offDiag.image Sym2.mk.uncurry ↔
          x ∈ P ∧ y ∈ P ∧ x ≠ y := by
        constructor
        · intro hp
          obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hp
          obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨ha, hb, hne⟩
          · exact ⟨hb, ha, Ne.symm hne⟩
        · intro ⟨hx, hy, hne⟩
          exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
      simp only [C, N, Finset.mem_union, Finset.mem_filter, Finset.mk_mem_sym2_iff,
        pair_dist, hoff]
      constructor
      · rintro (⟨⟨hx, hy⟩, he⟩ | ⟨⟨hx, hy⟩, he⟩)
        · exact ⟨hx, hy, fun h => by subst y; simp at he⟩
        · exact ⟨hx, hy, fun h => by subst y; rw [dist_self] at he; linarith⟩
      · rintro ⟨hx, hy, hne⟩
        rcases (hsep x hx y hy hne).eq_or_lt with he | he
        · exact Or.inl ⟨⟨hx, hy⟩, he.symm⟩
        · exact Or.inr ⟨⟨hx, hy⟩, he⟩
  change C.card + N.card = _
  rw [← Finset.card_union_of_disjoint hdisj, hcover, Sym2.card_image_offDiag]

private theorem contactNum_insert (P : Finset (Point d)) {x : Point d} (hx : x ∉ P) :
    contactNum (insert x P) = contactNum P + (P.filter (fun y => dist x y = 1)).card := by
  classical
  let A := P.filter (fun y => dist x y = 1)
  let C := P.sym2.filter (fun p => dist p.out.1 p.out.2 = 1)
  have hdisj : Disjoint (A.image (fun y => s(x, y))) C := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hC
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp
    exact hx (Finset.mk_mem_sym2_iff.mp (Finset.mem_filter.mp hC).1).1
  have hins : (insert x P).sym2.filter (fun p => dist p.out.1 p.out.2 = 1) =
      A.image (fun y => s(x, y)) ∪ C := by
    rw [Finset.sym2_insert, Finset.filter_union, Finset.filter_image]
    simp [Finset.filter_insert, pair_dist, A, C]
  have hcard : (A.image (fun y => s(x, y))).card = A.card :=
    Finset.card_image_of_injective _ (Sym2.mkEmbedding x).injective
  rw [contactNum, hins, Finset.card_union_of_disjoint hdisj, hcard, add_comm]
  rfl

/-- Split the contacts of disjoint sets into the two internal counts and the mixed count. -/
theorem contactNum_union (V R : Finset (Point d)) (hdisj : Disjoint V R) :
    contactNum (V ∪ R) = contactNum V +
      (∑ x ∈ R, (V.filter (fun y => dist x y = 1)).card) + contactNum R := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [contactNum]
  | @insert x R hx ih =>
    have hxV : x ∉ V := fun hxV => Finset.disjoint_left.mp hdisj hxV (Finset.mem_insert_self _ _)
    have hVR : Disjoint V R := hdisj.mono_right (Finset.subset_insert _ _)
    have hxUnion : x ∉ V ∪ R := by simp [hxV, hx]
    have hsplit : ((V ∪ R).filter (fun y => dist x y = 1)).card =
        (V.filter (fun y => dist x y = 1)).card + (R.filter (fun y => dist x y = 1)).card := by
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (hVR.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [Finset.union_insert, contactNum_insert _ hxUnion, contactNum_insert _ hx,
      Finset.sum_insert hx, ih hVR, hsplit]
    ac_rfl

private theorem vertex_dist_sq (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (p q : Fin d × Bool) :
    dist (crossPolytopeVertex o b p) (crossPolytopeVertex o b q) ^ 2 =
      if p.1 = q.1 then (if p.2 = q.2 then 0 else 2) else 1 := by
  classical
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcenter : crossPolytopeVertex o b p - o = (signValue p.2 / Real.sqrt 2) • b p.1 := by
    simp [crossPolytopeVertex]
  have horth := orthonormal_iff_ite.mp b.orthonormal
  rw [dist_crossPolytopeVertex_sq, hcenter, norm_smul, b.orthonormal.1, mul_one, Real.norm_eq_abs,
    sq_abs, div_pow, hs2, b.repr_apply_apply, real_inner_smul_right, horth]
  by_cases hpq : p.1 = q.1
  · rw [ite_eq_left hpq, ite_eq_left hpq.symm]
    cases p.2 <;> cases q.2 <;> norm_num [signValue, div_eq_mul_inv, mul_assoc, hs]
  · rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq)]
    cases p.2 <;> norm_num [signValue]

/-- Distinct vertices of the signed cross-polytope are at distance at least one. -/
theorem crossPolytopeVertices_separated (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) :
    Separated (crossPolytopeVertices o b) := by
  classical
  intro x hx y hy hne
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
  apply (sq_le_sq₀ zero_le_one dist_nonneg).mp
  rw [vertex_dist_sq]
  by_cases h : p.1 = q.1
  · have hs : p.2 ≠ q.2 := fun hs => hne (congrArg _ (Prod.ext h hs))
    norm_num [h, hs]
  · norm_num [h]

private theorem vertex_noncontact_iff (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (p q : Fin d × Bool) :
    1 < dist (crossPolytopeVertex o b p) (crossPolytopeVertex o b q) ↔
      p.1 = q.1 ∧ p.2 ≠ q.2 := by
  rw [← sq_lt_sq₀ zero_le_one dist_nonneg, vertex_dist_sq]
  by_cases h : p.1 = q.1 <;> by_cases hs : p.2 = q.2 <;> norm_num [h, hs]

private theorem crossPolytope_noncontactNum (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) :
    noncontactNum (crossPolytopeVertices o b) = d := by
  classical
  let v := crossPolytopeVertex o b
  let a := fun i : Fin d => s(v (i, true), v (i, false))
  have hv := crossPolytopeVertex_injective o b
  have ha : Function.Injective a := by
    intro i j h
    rcases Sym2.eq_iff.mp h with ⟨he, _⟩ | ⟨he, _⟩
    · exact congrArg Prod.fst (hv he)
    · exact congrArg Prod.fst (hv he)
  have heq : (crossPolytopeVertices o b).sym2.filter (fun p =>
      1 < dist p.out.1 p.out.2) = Finset.univ.image a := by
    ext z
    induction z using Sym2.ind with
    | h x y =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, pair_dist, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨j, t⟩, _, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hij, hst⟩ := (vertex_noncontact_iff o b (i, s) (j, t)).mp hxy
        change i = j at hij
        subst j
        refine ⟨i, ?_⟩
        cases s <;> cases t
        · exact (hst rfl).elim
        · exact Sym2.eq_swap
        · rfl
        · exact (hst rfl).elim
      · rintro ⟨i, hi⟩
        have ht := Finset.mem_image_of_mem v (Finset.mem_univ (i, true))
        have hf := Finset.mem_image_of_mem v (Finset.mem_univ (i, false))
        have hd := (vertex_noncontact_iff o b (i, true) (i, false)).mpr
          ⟨rfl, by change true ≠ false; decide⟩
        rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨ht, hf⟩, hd⟩
        · exact ⟨⟨hf, ht⟩, by simpa only [dist_comm] using hd⟩
  rw [noncontactNum, heq, Finset.card_image_of_injective _ ha]
  simp

/-- A separated signed vertex set has exactly `2 * d * (d - 1)` contacts. -/
theorem crossPolytope_contactNum (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (hsep : Separated (crossPolytopeVertices o b)) :
    contactNum (crossPolytopeVertices o b) = 2 * d * (d - 1) := by
  have h := contactNum_add_noncontactNum _ hsep
  rw [crossPolytope_noncontactNum, crossPolytopeVertices_card, Nat.choose_two_right,
    Nat.mul_assoc 2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  have he : d * (2 * d) = 2 * d * d := by ring
  simp only [Nat.mul_sub_left_distrib, mul_one] at h ⊢
  rw [he] at h
  omega

private theorem separated_subset {P Q : Finset (Point d)} (hsep : Separated P) (hQP : Q ⊆ P) :
    Separated Q :=
  fun x hx y hy hne => hsep x (hQP hx) y (hQP hy) hne

private theorem noncontactNum_mono {P Q : Finset (Point d)} (hPQ : P ⊆ Q) :
    noncontactNum P ≤ noncontactNum Q := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sym2_mono hPQ))

/-- The contact tally for a separated cross-polytope with three extra points. -/
theorem contactNum_le_expectedContacts_of_vertices_subset
    (hd : 0 < d) (P : Finset (Point d)) (hcard : P.card = 2 * d + 3) (hsep : Separated P)
    (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (hV : crossPolytopeVertices o b ⊆ P) :
    contactNum P ≤ expectedContacts d := by
  classical
  let V := crossPolytopeVertices o b
  let R := P \ V
  have hR : R ⊆ P := Finset.sdiff_subset
  have hdisj : Disjoint V R := Finset.disjoint_sdiff
  have hRcard : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset hV, hcard, crossPolytopeVertices_card]
    omega
  have hsepR := separated_subset hsep hR
  have hsepRV (x : Point d) (hx : x ∈ R) (y : Point d) (hy : y ∈ V) : 1 ≤ dist x y :=
    hsep x (hR hx) y (hV hy) (fun h => Finset.disjoint_left.mp hdisj (h ▸ hy) hx)
  let c := crossPolytopeContactCount o b
  have hc (x : Point d) (hx : x ∈ R) : c x ≤ d :=
    (crossPolytope_contact_classification hd o b x (hsepRV x hx)).1
  let F := R.filter (fun x => c x = d)
  let B := R.filter (fun x => c x ≠ d)
  have hFB : F.card + B.card = 3 :=
    (Finset.card_filter_add_card_filter_not (s := R) (fun x => c x = d)).trans hRcard
  have hbudget : (∑ x ∈ R, c x) + B.card ≤ 3 * d := by
    have hsum : (∑ x ∈ R, (if c x = d then 0 else 1 : ℕ)) = B.card := by
      simp [Finset.sum_ite, B]
    rw [← hsum, ← Finset.sum_add_distrib, ← hRcard, ← Finset.sum_const_nat (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro x hx
    have hcx := hc x hx
    by_cases h : c x = d
    · simp [h]
    · simp [h]
      omega
  have hsplit : contactNum P = contactNum V + (∑ x ∈ R, c x) + contactNum R := by
    have h := contactNum_union V R hdisj
    rw [Finset.union_sdiff_of_subset hV] at h
    exact h
  have hinternal : contactNum V + 3 * d = 2 * d * d + d := by
    rw [crossPolytope_contactNum o b (separated_subset hsep hV),
      Nat.mul_sub_left_distrib, mul_one]
    have hle : 2 * d ≤ 2 * d * d := by
      simpa only [mul_one] using Nat.mul_le_mul_left (2 * d) (show 1 ≤ d from hd)
    omega
  have hRtotal : contactNum R + noncontactNum R = 3 := by
    rw [contactNum_add_noncontactNum R hsepR, hRcard]
    decide
  by_cases he : Exceptional d
  · rw [expectedContacts, ite_eq_left he]
    omega
  · have hFsubset : F ⊆ R := Finset.filter_subset _ _
    have hFcontact : contactNum F = 0 := by
      rw [contactNum, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p
      induction p using Sym2.ind with
      | h x y =>
        rw [Finset.mk_mem_sym2_iff, pair_dist]
        rintro ⟨hx, hy⟩ hxy
        have ⟨hxR, hxc⟩ := Finset.mem_filter.mp hx
        have ⟨hyR, hyc⟩ := Finset.mem_filter.mp hy
        exact he (exceptional_of_full_crossPolytope_contacts hd o b
          (hsepRV x hxR) (hsepRV y hyR) hxc hyc hxy)
    have hFnoncontact : noncontactNum F = F.card.choose 2 := by
      simpa only [hFcontact, zero_add] using
        contactNum_add_noncontactNum F (separated_subset hsepR hFsubset)
    have hmissing := noncontactNum_mono hFsubset
    rw [hFnoncontact] at hmissing
    have hthree (k : ℕ) (hk : k ≤ 3) : 3 ≤ k.choose 2 + (3 - k) + 1 := by
      interval_cases k <;> decide
    have hcases := hthree F.card (by omega)
    rw [expectedContacts, ite_eq_right he]
    omega

/-- The upper bound holds for every separated set of size `2 * d + 3` in dimension `d ≥ 10`. -/
theorem contactNum_le_expectedContacts (d : ℕ) (hd : 10 ≤ d)
    (P : Finset (Point d)) (hcard : P.card = 2 * d + 3) (hsep : Separated P) :
    contactNum P ≤ expectedContacts d := by
  classical
  by_cases h : contactNum P ≤ expectedContacts d
  · exact h
  have htarget : 2 * d * d + d + 1 ≤ expectedContacts d := by
    unfold expectedContacts
    split <;> omega
  have htotal : contactNum P + noncontactNum P = 2 * d * d + 5 * d + 3 := by
    rw [contactNum_add_noncontactNum P hsep, hcard, Nat.choose_two_right,
      show 2 * d + 3 - 1 = (d + 1) * 2 by omega, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
    ring
  have hnoncontact : noncontactNum P ≤ 4 * d + 2 := by omega
  obtain ⟨o, b, hV⟩ := (containsCrossPolytope_iff_exists_vertices_subset P).mp
    (theorem1_i d P hd hcard hsep hnoncontact)
  exact contactNum_le_expectedContacts_of_vertices_subset (by omega) P hcard hsep o b hV

/-- The upper-bound direction of Theorem 1(ii), using the existing supremum definition. -/
theorem theorem1_ii_upper (d : ℕ) (hd : 10 ≤ d) :
    f d (2 * d + 3) ≤ expectedContacts d := by
  unfold f
  exact ciSup_le' (fun P => ciSup_le' (fun hcard =>
    ciSup_le' (fun hsep => contactNum_le_expectedContacts d hd P hcard hsep)))

end Erdos1084

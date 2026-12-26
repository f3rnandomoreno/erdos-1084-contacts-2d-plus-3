/- Authors: Sol High -/
module

public import Erdos1084.LowerBound

@[expose] public section

/-! The nonexceptional lower-bound construction of Section 3. -/
namespace Erdos1084

open scoped BigOperators EuclideanGeometry

variable {d : ℕ}

private theorem one_lt_contactThreshold (hd : 5 ≤ d) : 1 < contactThreshold d := by
  have hdR : 5 ≤ (d : ℝ) := by exact_mod_cast hd
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs' : Real.sqrt 2 < 3 / 2 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)).mp
    rw [hs]
    norm_num
  have hr : 1 + Real.sqrt 2 < Real.sqrt ((d : ℝ) + 1) := by
    apply (Real.lt_sqrt (by positivity)).mpr
    nlinarith only [hdR, hs, hs']
  have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg 2)
    (show 0 ≤ Real.sqrt ((d : ℝ) + 1) - 1 by linarith [Real.sqrt_nonneg (2 : ℝ)])).mpr
    (show Real.sqrt 2 < Real.sqrt ((d : ℝ) + 1) - 1 by linarith)
  unfold contactThreshold
  linarith only [hsq, hs]

/-- The natural floor supplies two disjoint negative blocks and straddles the threshold. -/
theorem contactThreshold_floor_bounds (hd : 5 ≤ d) (he : ¬ Exceptional d) :
    let h := ⌊contactThreshold d⌋₊
    1 ≤ h ∧ (h : ℝ) < contactThreshold d ∧ contactThreshold d < (h : ℝ) + 1 ∧
      2 * h ≤ d - 1 := by
  let h := ⌊contactThreshold d⌋₊
  have h₁ := one_lt_contactThreshold hd
  have hle : (h : ℝ) ≤ contactThreshold d := Nat.floor_le (by linarith)
  have hne : (h : ℝ) ≠ contactThreshold d :=
    fun e => he ((contactThreshold_integral_iff_exceptional d).mp ⟨h, e.symm⟩)
  refine ⟨Nat.le_floor (by simpa using h₁.le), lt_of_le_of_ne hle hne,
    Nat.lt_floor_add_one _, ?_⟩
  have hdR : 5 ≤ (d : ℝ) := by exact_mod_cast hd
  have hr : (3 / 2 : ℝ) ≤ Real.sqrt ((d : ℝ) + 1) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hsq : (Real.sqrt ((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hcapacity : 2 * (h : ℝ) ≤ (d : ℝ) - 1 := by
    unfold contactThreshold at hle
    nlinarith only [hle, hr, hsq]
  have hcapacity' : 2 * (h : ℝ) + 1 ≤ (d : ℝ) := by linarith
  have h' : 2 * h + 1 ≤ d := by exact_mod_cast hcapacity'
  omega

private theorem contactRadius_positive (hd : 5 ≤ d) : 0 < contactRadius d := by
  have : 0 < d := by omega
  unfold contactRadius
  positivity

private theorem contactRadius_sq_lt_half (hd : 5 ≤ d) : contactRadius d ^ 2 < 1 / 2 := by
  have hc := contactRadius_positive hd
  have h := mul_lt_mul_of_pos_left (one_lt_contactThreshold hd)
    (show 0 < 4 * contactRadius d ^ 2 by positivity)
  rw [contactThreshold_mul (by omega), mul_one] at h
  linarith

/-- The discriminant of the quadratic for the remaining coordinates. -/
noncomputable def lowerDiscriminant (d : ℕ) (u : ℝ) : ℝ :=
  2 + 4 * ((d : ℝ) - 1) * (1 / 2 - u ^ 2)

/-- The larger root of the cross-polytope contact equation for a prescribed first coordinate. -/
noncomputable def lowerRoot (d : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt 2 + Real.sqrt (lowerDiscriminant d u)) / (2 * ((d : ℝ) - 1))

@[fun_prop]
theorem continuous_lowerRoot (d : ℕ) : Continuous (lowerRoot d) := by
  unfold lowerRoot lowerDiscriminant
  fun_prop

private theorem sq_le_contactRadius_sq {u : ℝ} (hu : |u| ≤ contactRadius d) :
    u ^ 2 ≤ contactRadius d ^ 2 := by
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg u) ((abs_nonneg u).trans hu)).mpr hu

/-- On the closed coordinate interval the larger root solves the contact equation. -/
theorem lowerRoot_equation (hd : 5 ≤ d) {u : ℝ} (hu : |u| ≤ contactRadius d) :
    u ^ 2 + ((d : ℝ) - 1) * lowerRoot d u ^ 2 - 1 / 2 = Real.sqrt 2 * lowerRoot d u := by
  let D := (d : ℝ) - 1
  let a := lowerRoot d u
  have hdR : 5 ≤ (d : ℝ) := by exact_mod_cast hd
  have hD : 0 < D := by dsimp [D]; linarith
  have hu2 := (sq_le_contactRadius_sq hu).trans_lt (contactRadius_sq_lt_half hd)
  have hdisc : 0 ≤ lowerDiscriminant d u := by unfold lowerDiscriminant; positivity
  have hs := Real.sq_sqrt hdisc
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : a * (2 * D) = Real.sqrt 2 + Real.sqrt (lowerDiscriminant d u) :=
    (eq_div_iff (by positivity)).mp rfl
  have ha' : 2 * D * a - Real.sqrt 2 = Real.sqrt (lowerDiscriminant d u) := by
    linarith only [ha, mul_comm a (2 * D)]
  have heq : (4 * D) * (u ^ 2 + D * a ^ 2 - 1 / 2 - Real.sqrt 2 * a) = 0 := by
    calc
      _ = (2 * D * a - Real.sqrt 2) ^ 2 - lowerDiscriminant d u := by
        change _ = (2 * D * a - Real.sqrt 2) ^ 2 - (2 + 4 * D * (1 / 2 - u ^ 2))
        linear_combination -hs2
      _ = 0 := by rw [ha', hs, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (by positivity))

/-- The larger root agrees with the sign-point radius at both endpoints. -/
theorem lowerRoot_endpoints (hd : 5 ≤ d) :
    lowerRoot d (-contactRadius d) = contactRadius d ∧
      lowerRoot d (contactRadius d) = contactRadius d := by
  let c := contactRadius d
  let D := (d : ℝ) - 1
  have hdR : 5 ≤ (d : ℝ) := by exact_mod_cast hd
  have hD : 0 < D := by dsimp [D]; linarith
  have hc : 0 < c := contactRadius_positive hd
  have hc2 : c ^ 2 < 1 / 2 := contactRadius_sq_lt_half hd
  have hceq : c ^ 2 + D * c ^ 2 - 1 / 2 = Real.sqrt 2 * c := by
    have h := (contactRadius_eq_iff (by omega : 0 < d) hc.le).mp rfl
    dsimp only [D]
    linear_combination h
  have hlarge : Real.sqrt 2 < D * c := by
    apply lt_of_mul_lt_mul_right _ hc.le
    nlinarith only [hceq, hc2]
  have hdisc : 0 ≤ lowerDiscriminant d c := by unfold lowerDiscriminant; positivity
  have hsq : (2 * D * c - Real.sqrt 2) ^ 2 = lowerDiscriminant d c := by
    have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    change (2 * D * c - Real.sqrt 2) ^ 2 = 2 + 4 * D * (1 / 2 - c ^ 2)
    linear_combination 4 * D * hceq + hs2
  have hrad : Real.sqrt (lowerDiscriminant d c) = 2 * D * c - Real.sqrt 2 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg (2 : ℝ)])).mp
    rw [Real.sq_sqrt hdisc, hsq]
  have hpos : lowerRoot d c = c := by
    unfold lowerRoot
    apply (div_eq_iff (show 2 * D ≠ 0 by positivity)).mpr
    rw [hrad]
    ring
  refine ⟨?_, hpos⟩
  simpa only [lowerRoot, lowerDiscriminant, neg_sq] using hpos

/-- The interior first coordinate is strictly smaller in absolute value than the others. -/
theorem abs_lt_lowerRoot (hd : 5 ≤ d) {u : ℝ} (hu : |u| < contactRadius d) :
    |u| < lowerRoot d u := by
  have hdR : 5 ≤ (d : ℝ) := by exact_mod_cast hd
  have hD : 0 ≤ (d : ℝ) - 1 := by linarith
  have hu2 := sq_le_contactRadius_sq hu.le
  have hdisc : lowerDiscriminant d (contactRadius d) ≤ lowerDiscriminant d u := by
    unfold lowerDiscriminant
    gcongr
  have hroot : lowerRoot d (contactRadius d) ≤ lowerRoot d u := by
    unfold lowerRoot
    gcongr
  rw [(lowerRoot_endpoints hd).2] at hroot
  exact hu.trans_le hroot

/-- Squared distance to a sign point with `h` negative coordinates away from the first,
minus one. -/
noncomputable def lowerDistanceGap (d h : ℕ) (u : ℝ) : ℝ :=
  (u - contactRadius d) ^ 2 + ((d : ℝ) - 1 - h) * (lowerRoot d u - contactRadius d) ^ 2 +
    (h : ℝ) * (lowerRoot d u + contactRadius d) ^ 2 - 1

/-- The distance gap vanishes at an interior first coordinate. -/
theorem exists_lowerDistanceGap_eq_zero (hd : 5 ≤ d) {h : ℕ}
    (hlo : (h : ℝ) < contactThreshold d) (hhi : contactThreshold d < (h : ℝ) + 1) :
    ∃ u : ℝ, |u| < contactRadius d ∧ lowerDistanceGap d h u = 0 := by
  let c := contactRadius d
  have hc : 0 < c := contactRadius_positive hd
  have hc4 : 0 < 4 * c ^ 2 := by positivity
  have hth : (4 * c ^ 2) * contactThreshold d = 1 := contactThreshold_mul (by omega)
  have hend := lowerRoot_endpoints hd
  have hleft : 0 < lowerDistanceGap d h (-c) := by
    unfold lowerDistanceGap
    rw [hend.1]
    have hsign := mul_lt_mul_of_pos_left hhi hc4
    rw [hth] at hsign
    change 0 < (-c - c) ^ 2 + _ * (c - c) ^ 2 + (h : ℝ) * (c + c) ^ 2 - 1
    nlinarith only [hsign]
  have hright : lowerDistanceGap d h c < 0 := by
    unfold lowerDistanceGap
    rw [hend.2]
    have hsign := mul_lt_mul_of_pos_left hlo hc4
    rw [hth] at hsign
    change (c - c) ^ 2 + _ * (c - c) ^ 2 + (h : ℝ) * (c + c) ^ 2 - 1 < 0
    nlinarith only [hsign]
  have hcont : Continuous (lowerDistanceGap d h) := by
    unfold lowerDistanceGap
    fun_prop
  obtain ⟨u, hu, hzero⟩ := intermediate_value_Icc' (show -c ≤ c by linarith)
    hcont.continuousOn ⟨hright.le, hleft.le⟩
  refine ⟨u, abs_lt.mpr ⟨?_, ?_⟩, hzero⟩
  · exact lt_of_le_of_ne hu.1 (by rintro rfl; exact hleft.ne' hzero)
  · exact lt_of_le_of_ne hu.2 (by rintro rfl; exact hright.ne hzero)

private noncomputable def lowerPoint (i₀ : Fin d) (u : ℝ) : Point d :=
  WithLp.toLp 2 (fun i => if i = i₀ then u else lowerRoot d u)

private theorem card_erase_univ (i₀ : Fin d) :
    (Finset.univ.erase i₀).card = d - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private theorem lowerPoint_norm_sq (hd : 5 ≤ d) (i₀ : Fin d) (u : ℝ) :
    ‖lowerPoint i₀ u‖ ^ 2 = u ^ 2 + ((d : ℝ) - 1) * lowerRoot d u ^ 2 := by
  classical
  have hdpos : 1 ≤ d := by omega
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  simp only [Real.norm_eq_abs, sq_abs, lowerPoint, WithLp.ofLp_toLp, ite_true]
  rw [Finset.sum_congr rfl (fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1]),
    Finset.sum_const, nsmul_eq_mul, card_erase_univ, Nat.cast_sub hdpos, Nat.cast_one, add_comm]

/-- At the interior coordinate the extra point touches precisely the positive vertices
on the other axes. -/
private theorem lowerPoint_vertex_contacts (hd : 5 ≤ d) (i₀ : Fin d) {u : ℝ}
    (hu : |u| < contactRadius d) :
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    (∀ v ∈ crossPolytopeVertices 0 b, 1 ≤ dist (lowerPoint i₀ u) v) ∧
      crossPolytopeContactCount 0 b (lowerPoint i₀ u) = d - 1 := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let x := lowerPoint i₀ u
  let a := lowerRoot d u
  have ha := abs_lt_lowerRoot hd hu
  have hpos : 0 < a := (abs_nonneg u).trans_lt ha
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have heq : ‖x‖ ^ 2 - 1 / 2 = Real.sqrt 2 * a := by
    rw [lowerPoint_norm_sq hd]
    exact lowerRoot_equation hd hu.le
  have hcoord (i : Fin d) : (b.repr (x - 0)) i = if i = i₀ then u else a := by
    rw [sub_zero, EuclideanSpace.basisFun_repr]
    rfl
  have hv (i : Fin d) (s : Bool) :
      dist x (crossPolytopeVertex 0 b (i, s)) ^ 2 =
        1 + Real.sqrt 2 * (a - signValue s * (if i = i₀ then u else a)) := by
    rw [dist_crossPolytopeVertex_sq, hcoord, sub_zero]
    linarith only [heq]
  have hfirst (s : Bool) : signValue s * u < a := by
    cases s
    · simpa [signValue] using (neg_le_abs u).trans_lt ha
    · simpa [signValue] using (le_abs_self u).trans_lt ha
  have hsep (i : Fin d) (s : Bool) : 1 ≤ dist x (crossPolytopeVertex 0 b (i, s)) := by
    apply (sq_le_sq₀ zero_le_one dist_nonneg).mp
    rw [hv, one_pow]
    have h : signValue s * (if i = i₀ then u else a) ≤ a := by
      by_cases hi : i = i₀
      · simpa [hi] using (hfirst s).le
      · cases s <;> simp [hi, signValue]
        linarith
    linarith only [mul_nonneg hs.le (sub_nonneg.mpr h)]
  have hcontact (i : Fin d) (s : Bool) :
      dist x (crossPolytopeVertex 0 b (i, s)) = 1 ↔ i ≠ i₀ ∧ s = true := by
    rw [← sq_eq_sq₀ dist_nonneg zero_le_one, hv, one_pow, add_eq_left,
      mul_eq_zero, or_iff_right hs.ne', sub_eq_zero]
    by_cases hi : i = i₀
    · simp [hi, (hfirst s).ne']
    · cases s <;> simp [hi, signValue]
      linarith
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hv
    exact hsep i s
  · have hfilter :
        (Finset.univ.filter fun p : Fin d × Bool => dist x (crossPolytopeVertex 0 b p) = 1) =
          (Finset.univ.erase i₀) ×ˢ ({true} : Finset Bool) := by
      ext ⟨i, s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcontact,
        Finset.mem_product, Finset.mem_erase, and_true, Finset.mem_singleton]
    change crossPolytopeContactCount 0 b x = d - 1
    rw [crossPolytopeContactCount, crossPolytopeVertices, Finset.filter_image,
      Finset.card_image_of_injective _ (crossPolytopeVertex_injective 0 b)]
    change (Finset.univ.filter
      (fun p : Fin d × Bool => dist x (crossPolytopeVertex 0 b p) = 1)).card = _
    rw [hfilter, Finset.card_product, card_erase_univ, Finset.card_singleton, mul_one]

private theorem lowerPoint_signPoint_dist_sq (hd : 5 ≤ d) (i₀ : Fin d) (u : ℝ)
    (A : Finset (Fin d)) (hA : i₀ ∉ A) :
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    dist (lowerPoint i₀ u) (signPoint 0 b (signsWithNegatives A)) ^ 2 =
      lowerDistanceGap d A.card u + 1 := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let c := contactRadius d
  let a := lowerRoot d u
  let y := signPoint 0 b (signsWithNegatives A)
  let T := (Finset.univ : Finset (Fin d)).erase i₀
  have hy (i : Fin d) : y.ofLp i = if i ∈ A then -c else c := by
    have hc := signPoint_coord 0 b (signsWithNegatives A) i
    change (b.repr (y - 0)) i = _ at hc
    rw [sub_zero, EuclideanSpace.basisFun_repr] at hc
    rw [hc]
    by_cases hi : i ∈ A <;> simp [signValue, signsWithNegatives, hi, c]
  have hfilter : T.filter (fun i => i ∈ A) = A := by
    ext i
    simp only [T, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_iff_right_of_imp (fun hi e => hA (e ▸ hi))
  have hdpos : 1 ≤ d := by omega
  have hcount : ((T.filter (fun i => i ∉ A)).card : ℝ) = (d : ℝ) - 1 - A.card := by
    have h := Finset.card_filter_add_card_filter_not (s := T) (p := fun i => i ∈ A)
    rw [hfilter, card_erase_univ] at h
    have hR : (A.card : ℝ) + ((T.filter (fun i => i ∉ A)).card : ℝ) =
        ((d - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hdpos, Nat.cast_one] at hR
    linarith
  change dist (lowerPoint i₀ u) y ^ 2 = _
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, lowerPoint, ite_true, hy,
    ite_eq_right hA]
  change (∑ i ∈ T, ((if i = i₀ then u else a) - (if i ∈ A then -c else c)) ^ 2)
    + (u - c) ^ 2 = _
  rw [Finset.sum_congr rfl (g := fun i => if i ∈ A then (a + c) ^ 2 else (a - c) ^ 2)
    (fun i hi => by
      rw [ite_eq_right (Finset.mem_erase.mp hi).1]
      by_cases hm : i ∈ A <;> simp [hm, sub_neg_eq_add]),
    Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hfilter, hcount]
  unfold lowerDistanceGap
  change _ = (u - c) ^ 2 + ((d : ℝ) - 1 - A.card) * (a - c) ^ 2 +
    (A.card : ℝ) * (a + c) ^ 2 - 1 + 1
  ring

private theorem exists_disjoint_negative_sets (hd : 0 < d) {h : ℕ} (hcap : 2 * h ≤ d - 1) :
    ∃ A B : Finset (Fin d), A.card = h ∧ B.card = h ∧ Disjoint A B ∧
      (⟨0, hd⟩ : Fin d) ∉ A ∧ (⟨0, hd⟩ : Fin d) ∉ B := by
  obtain ⟨C, hcard, hdisj⟩ := exists_disjoint_coordinate_blocks 2 h hcap
  let e := (Fin.succEmb (d - 1)).trans (Fin.castLEEmb (show d - 1 + 1 ≤ d by omega))
  have hzero (i : Fin 2) : (⟨0, hd⟩ : Fin d) ∉ (C i).map e := by
    intro hi
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
    have := congrArg Fin.val hj
    change j.val + 1 = 0 at this
    omega
  exact ⟨(C 0).map e, (C 1).map e, by simp [hcard], by simp [hcard],
    (Finset.disjoint_map e).mpr (hdisj (by decide)), hzero 0, hzero 1⟩

private theorem contactNum_singleton (x : Point d) : contactNum {x} = 0 := by
  classical
  have hsep : Separated ({x} : Finset (Point d)) := by
    intro a ha b hb hab
    simp only [Finset.mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  have h := contactNum_add_noncontactNum {x} hsep
  simp at h
  omega

/-- Two unit distances through one point and a strict third distance give exactly two contacts. -/
private theorem three_point_tally {x y z : Point d}
    (hxy : dist x y = 1) (hxz : dist x z = 1) (hyz : 1 < dist y z) :
    let R : Finset (Point d) := {x, y, z}
    R.card = 3 ∧ Separated R ∧ contactNum R = 2 := by
  classical
  have hxy' : x ≠ y := dist_pos.mp (hxy.symm ▸ zero_lt_one)
  have hxz' : x ≠ z := dist_pos.mp (hxz.symm ▸ zero_lt_one)
  have hyz' : y ≠ z := dist_pos.mp (zero_lt_one.trans hyz)
  have hx : x ∉ ({y, z} : Finset (Point d)) := by simp [hxy', hxz']
  have hpair : contactNum ({y, z} : Finset (Point d)) = 0 := by
    have hdisj : Disjoint ({y} : Finset (Point d)) {z} := by simp [hyz']
    have h := contactNum_union {y} {z} hdisj
    simpa [contactNum_singleton, dist_comm z y, hyz.ne', Finset.filter_singleton] using h
  have hdisj : Disjoint ({y, z} : Finset (Point d)) {x} :=
    (Finset.disjoint_singleton_left.mpr hx).symm
  have hR : ({y, z} : Finset (Point d)) ∪ {x} = {x, y, z} := by
    rw [Finset.union_comm, Finset.singleton_union]
  have hcontact := contactNum_union {y, z} {x} hdisj
  rw [hR, hpair, Finset.sum_singleton, contactNum_singleton] at hcontact
  have hfilter : ({y, z} : Finset (Point d)).filter (fun p => dist x p = 1) = {y, z} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact and_iff_left_of_imp (by rintro (rfl | rfl) <;> assumption)
  rw [hfilter, Finset.card_pair hyz'] at hcontact
  refine ⟨by rw [Finset.card_insert_of_notMem hx, Finset.card_pair hyz'], ?_, by simpa using hcontact⟩
  intro p hp q hq hpq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact (hpq rfl).elim
  · exact hxy.ge
  · exact hxz.ge
  · rw [dist_comm, hxy]
  · exact (hpq rfl).elim
  · exact hyz.le
  · rw [dist_comm, hxz]
  · rw [dist_comm]; exact hyz.le
  · exact (hpq rfl).elim

/-- The nonexceptional construction attains the claimed contact count in every dimension
at least five. -/
theorem exists_nonexceptional_configuration (d : ℕ) (hd : 5 ≤ d) (he : ¬ Exceptional d) :
    ∃ P : Finset (Point d), P.card = 2 * d + 3 ∧ Separated P ∧
      contactNum P = 2 * d * d + d + 1 := by
  classical
  let h := ⌊contactThreshold d⌋₊
  obtain ⟨hpos, hlo, hhi, hcap⟩ := contactThreshold_floor_bounds hd he
  change 1 ≤ h at hpos
  change (h : ℝ) < contactThreshold d at hlo
  change contactThreshold d < (h : ℝ) + 1 at hhi
  change 2 * h ≤ d - 1 at hcap
  have hdpos : 0 < d := by omega
  let i₀ : Fin d := ⟨0, hdpos⟩
  obtain ⟨A, B, hAcard, hBcard, hAB, hA, hB⟩ := exists_disjoint_negative_sets hdpos hcap
  obtain ⟨u, hu, hgap⟩ := exists_lowerDistanceGap_eq_zero hd hlo hhi
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let x := lowerPoint i₀ u
  let y := signPoint 0 b (signsWithNegatives A)
  let z := signPoint 0 b (signsWithNegatives B)
  have hdist (C : Finset (Fin d)) (hC : i₀ ∉ C) (hcard : C.card = h) :
      dist x (signPoint 0 b (signsWithNegatives C)) = 1 := by
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [lowerPoint_signPoint_dist_sq hd i₀ u C hC, hcard, hgap, zero_add, one_pow]
  have hxy : dist x y = 1 := hdist A hA hAcard
  have hxz : dist x z = 1 := hdist B hB hBcard
  have hHamming : contactThreshold d <
      (hammingDist (signsWithNegatives A) (signsWithNegatives B) : ℝ) := by
    rw [hammingDist_signsWithNegatives_of_disjoint hAB, hAcard, hBcard, Nat.cast_add]
    have hposR : (1 : ℝ) ≤ h := by exact_mod_cast hpos
    linarith
  have hyz : 1 < dist y z := by
    apply lt_of_le_of_ne
      ((signPoint_dist_ge_one_iff hdpos 0 b _ _).mpr hHamming.le)
    exact fun e => hHamming.ne ((signPoint_dist_eq_one_iff hdpos 0 b _ _).mp e.symm)
  obtain ⟨hxsep, hxcount⟩ := lowerPoint_vertex_contacts hd i₀ hu
  have hysep := signPoint_separated hdpos 0 b (signsWithNegatives A)
  have hzsep := signPoint_separated hdpos 0 b (signsWithNegatives B)
  have hycount : crossPolytopeContactCount 0 b y = d :=
    (crossPolytope_contact_classification hdpos 0 b y hysep).2.mpr ⟨_, rfl⟩
  have hzcount : crossPolytopeContactCount 0 b z = d :=
    (crossPolytope_contact_classification hdpos 0 b z hzsep).2.mpr ⟨_, rfl⟩
  let R : Finset (Point d) := {x, y, z}
  obtain ⟨hRcard, hRsep, hRcount⟩ := three_point_tally hxy hxz hyz
  have hcross : ∀ p ∈ R, ∀ v ∈ crossPolytopeVertices 0 b, 1 ≤ dist p v := by
    intro p hp
    change p ∈ ({x, y, z} : Finset (Point d)) at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hxsep
    · exact hysep
    · exact hzsep
  have hmix : (∑ p ∈ R, crossPolytopeContactCount 0 b p) = (d - 1) + d + d := by
    have hxy' : x ≠ y := dist_pos.mp (hxy.symm ▸ zero_lt_one)
    have hxz' : x ≠ z := dist_pos.mp (hxz.symm ▸ zero_lt_one)
    have hyz' : y ≠ z := dist_pos.mp (zero_lt_one.trans hyz)
    have hx : x ∉ ({y, z} : Finset (Point d)) := by simp [hxy', hxz']
    have hy : y ∉ ({z} : Finset (Point d)) := by simpa using hyz'
    change (∑ p ∈ ({x, y, z} : Finset (Point d)), crossPolytopeContactCount 0 b p) = _
    rw [Finset.sum_insert hx, Finset.sum_insert hy, Finset.sum_singleton,
      hxcount, hycount, hzcount, add_assoc]
  obtain ⟨hcard, hsep, htotal⟩ := crossPolytope_union_tally 0 b R hRsep hcross
  refine ⟨crossPolytopeVertices 0 b ∪ R, hcard.trans (by rw [hRcard]), hsep, ?_⟩
  rw [htotal, hmix, hRcount, Nat.mul_sub_left_distrib, mul_one]
  have hle : 2 * d ≤ 2 * d * d := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2 * d) (show 1 ≤ d from hdpos)
  omega

/-- The nonexceptional case of Theorem 1(iii). -/
theorem theorem1_iii_nonexceptional (d : ℕ) (hd : 5 ≤ d) (he : ¬ Exceptional d) :
    expectedContacts d ≤ f d (2 * d + 3) := by
  obtain ⟨P, hcard, hsep, hcontacts⟩ := exists_nonexceptional_configuration d hd he
  rw [expectedContacts, ite_eq_right he, ← hcontacts]
  exact contactNum_le_f P hcard hsep

/-- Theorem 1(iii), in the finite-set formulation. -/
theorem theorem1_iii : lowerGoal := by
  intro d hd
  by_cases he : Exceptional d
  · exact theorem1_iii_exceptional d hd he
  · exact theorem1_iii_nonexceptional d hd he

/-- Theorem 1(ii), in the finite-set formulation. -/
theorem theorem1_ii : equalityGoal := by
  intro d hd
  exact le_antisymm (theorem1_ii_upper d hd) (theorem1_iii d (by omega))

end Erdos1084

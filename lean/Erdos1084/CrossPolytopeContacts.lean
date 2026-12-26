module

public import Erdos1084.Statements

@[expose] public section

/-! Contacts with a regular cross-polytope of edge length one (Section 3). -/
namespace Erdos1084

open scoped BigOperators EuclideanGeometry

variable {d : ℕ}

/-- A Boolean encodes a sign, with `true` denoting the positive sign. -/
def signValue (s : Bool) : ℝ := if s then 1 else -1

/-- The vertex on the indicated signed axis of a regular cross-polytope of edge one. -/
noncomputable def crossPolytopeVertex (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (p : Fin d × Bool) : Point d :=
  o + (signValue p.2 / Real.sqrt 2) • b p.1

open Classical in
/-- The vertex set of a translated regular cross-polytope of edge one. -/
noncomputable def crossPolytopeVertices (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) : Finset (Point d) :=
  Finset.univ.image (crossPolytopeVertex o b)

open Classical in
/-- The number of vertices at unit distance from the given point. -/
noncomputable def crossPolytopeContactCount (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) (x : Point d) : ℕ :=
  ((crossPolytopeVertices o b).filter (fun v => dist x v = 1)).card

/-- In positive dimension, the coordinate magnitude of a separated point with full contacts. -/
noncomputable def contactRadius (d : ℕ) : ℝ :=
  (1 + Real.sqrt (d + 1)) / (Real.sqrt 2 * d)

/-- The Hamming distance required for two sign points to be in contact. -/
noncomputable def contactThreshold (d : ℕ) : ℝ :=
  (Real.sqrt (d + 1) - 1) ^ 2 / 2

/-- A point whose coordinates relative to the center are the indicated signed magnitudes. -/
noncomputable def signPoint (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (s : Fin d → Bool) : Point d :=
  o + b.repr.symm (WithLp.toLp 2 (fun i => signValue (s i) * contactRadius d))

private theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem signValue_sq (s : Bool) : (signValue s) ^ 2 = 1 := by
  cases s <;> norm_num [signValue]

private theorem signValue_injective : Function.Injective signValue := by
  intro s t h
  cases s <;> cases t <;> norm_num [signValue] at h <;> rfl

private theorem norm_sq_eq_sum_coords (b : OrthonormalBasis (Fin d) ℝ (Point d)) (x : Point d) :
    ‖x‖ ^ 2 = ∑ i, ((b.repr x) i) ^ 2 := by
  rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

theorem crossPolytopeVertex_injective (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) :
    Function.Injective (crossPolytopeVertex o b) := by
  classical
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have hvec : (signValue s / Real.sqrt 2) • b i = (signValue t / Real.sqrt 2) • b j :=
    add_left_cancel h
  have hcoord := congrArg (fun y : Point d => inner ℝ (b i) y) hvec
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hii : inner ℝ (b i) (b i) = 1 := by simp
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs : signValue s ≠ 0 := by
    intro hz
    have := signValue_sq s
    rw [hz] at this
    norm_num at this
  by_cases hij : i = j
  · subst j
    simp only [real_inner_smul_right, hii, mul_one] at hcoord
    exact Prod.ext rfl (signValue_injective ((div_left_inj₀ hsqrt).mp hcoord))
  · have hzero : inner ℝ (b i) (b j) = 0 := by rw [horth i j, ite_eq_right hij]
    simp only [real_inner_smul_right, hii, hzero, mul_one, mul_zero] at hcoord
    exact (div_ne_zero hs hsqrt hcoord).elim

theorem crossPolytopeVertices_card (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) :
    (crossPolytopeVertices o b).card = 2 * d := by
  classical
  rw [crossPolytopeVertices, Finset.card_image_of_injective _ (crossPolytopeVertex_injective o b)]
  simp [Nat.mul_comm]

/-- Gives the vertex set in the basis form used by the contact lemmas. -/
theorem containsCrossPolytope_iff_exists_vertices_subset (P : Finset (Point d)) :
    ContainsCrossPolytope d P ↔
      ∃ (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d)),
        crossPolytopeVertices o b ⊆ P := by
  classical
  constructor
  · rintro ⟨o, v, hv, hP⟩
    have hdim : Module.finrank ℝ (Point d) = Fintype.card (Fin d) :=
      finrank_euclideanSpace
    have hv' : Orthonormal ℝ ((Set.univ : Set (Fin d)).domRestrict v) :=
      hv.comp Subtype.val Subtype.val_injective
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hdim hv'
    refine ⟨o, b, ?_⟩
    intro x hx
    obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hx
    rw [crossPolytopeVertex, hb i (Set.mem_univ _)]
    cases s
    · simpa [signValue, neg_div, sub_eq_add_neg] using (hP i).2
    · simpa [signValue] using (hP i).1
  · rintro ⟨o, b, h⟩
    refine ⟨o, b, b.orthonormal, fun i => ⟨?_, ?_⟩⟩
    · have hmem := h (Finset.mem_image_of_mem (crossPolytopeVertex o b)
        (Finset.mem_univ (i, true)))
      simpa [crossPolytopeVertex, signValue] using hmem
    · have hmem := h (Finset.mem_image_of_mem (crossPolytopeVertex o b)
        (Finset.mem_univ (i, false)))
      simpa [crossPolytopeVertex, signValue, neg_div, sub_eq_add_neg] using hmem

private theorem contactRadius_pos (hd : 0 < d) : 0 < contactRadius d := by
  unfold contactRadius
  positivity

/-- The coordinate magnitude is the unique nonnegative root of the contact equation. -/
theorem contactRadius_eq_iff (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) :
    a = contactRadius d ↔ (d : ℝ) * a ^ 2 - 1 / 2 = Real.sqrt 2 * a := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr : 0 ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_nonneg _
  have hr2 : (Real.sqrt ((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have hiff : a = contactRadius d ↔ (d : ℝ) * (Real.sqrt 2 * a) - 1 =
      Real.sqrt ((d : ℝ) + 1) := by
    unfold contactRadius
    rw [eq_div_iff (mul_ne_zero hs.ne' hdR.ne')]
    constructor <;> intro h <;> linarith only [show a * (Real.sqrt 2 * d) =
      (d : ℝ) * (Real.sqrt 2 * a) by ring, h]
  rw [hiff]
  have hsq : ((d : ℝ) * (Real.sqrt 2 * a) - 1) ^ 2 - (d + 1) =
      (2 * (d : ℝ)) * ((d : ℝ) * a ^ 2 - 1 / 2 - Real.sqrt 2 * a) := by
    linear_combination ((d : ℝ) ^ 2 * a ^ 2) * sqrt_two_sq
  constructor
  · intro h
    rw [h, hr2, sub_self] at hsq
    rcases mul_eq_zero.mp hsq.symm with hz | hz
    · exact (show 2 * (d : ℝ) ≠ 0 by positivity) hz |>.elim
    · linarith
  · intro h
    have hlt : Real.sqrt 2 * a < (d : ℝ) * a ^ 2 := by linarith
    have hsa : Real.sqrt 2 < (d : ℝ) * a := by
      apply lt_of_mul_lt_mul_right _ ha
      calc
        Real.sqrt 2 * a < (d : ℝ) * a ^ 2 := hlt
        _ = ((d : ℝ) * a) * a := by ring
    have hnonneg : 0 ≤ (d : ℝ) * (Real.sqrt 2 * a) - 1 := by
      have hm := mul_lt_mul_of_pos_left hsa hs
      nlinarith only [hm, sqrt_two_sq]
    apply (sq_eq_sq₀ hnonneg hr).mp
    rw [hr2]
    rw [sub_eq_zero.mpr h, mul_zero] at hsq
    exact sub_eq_zero.mp hsq

theorem signPoint_coord (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (s : Fin d → Bool) (i : Fin d) :
    (b.repr (signPoint o b s - o)) i = signValue (s i) * contactRadius d := by
  simp [signPoint]

/-- Squared distance to a vertex, expressed in the corresponding centered coordinate. -/
theorem dist_crossPolytopeVertex_sq (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) (x : Point d) (p : Fin d × Bool) :
    dist x (crossPolytopeVertex o b p) ^ 2 = ‖x - o‖ ^ 2 + 1 / 2 -
      Real.sqrt 2 * (signValue p.2 * (b.repr (x - o)) p.1) := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  rw [crossPolytopeVertex, dist_eq_norm, ← sub_sub, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm (b p.1) (x - o), ← b.repr_apply_apply, norm_smul,
    b.orthonormal.1, mul_one, Real.norm_eq_abs, sq_abs, div_pow, signValue_sq, sqrt_two_sq]
  have hs' : Real.sqrt 2 * Real.sqrt 2 = 2 := by simpa only [pow_two] using sqrt_two_sq
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z * (signValue p.2 * (b.repr (x - o)) p.1)) hs']

private theorem sep_iff_coord (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (x : Point d) :
    (∀ v ∈ crossPolytopeVertices o b, 1 ≤ dist x v) ↔
      ∀ i, Real.sqrt 2 * |(b.repr (x - o)) i| ≤ ‖x - o‖ ^ 2 - 1 / 2 := by
  classical
  have hsv : ∀ p : Fin d × Bool, crossPolytopeVertex o b p ∈ crossPolytopeVertices o b :=
    fun p => Finset.mem_image_of_mem _ (Finset.mem_univ p)
  constructor
  · intro h i
    have hsq (s : Bool) := (sq_le_sq₀ zero_le_one dist_nonneg).mpr (h _ (hsv (i, s)))
    have hp := hsq true
    have hn := hsq false
    rw [dist_crossPolytopeVertex_sq] at hp hn
    simp only [signValue, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul] at hp hn
    rcases le_total 0 ((b.repr (x - o)) i) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      linarith
    · rw [abs_of_nonpos hneg]
      linarith
  · intro h v hv
    obtain ⟨⟨i, s⟩, _, rfl⟩ := Finset.mem_image.mp hv
    apply (sq_le_sq₀ zero_le_one dist_nonneg).mp
    rw [dist_crossPolytopeVertex_sq]
    have hmul := mul_le_mul_of_nonneg_left (le_abs_self ((b.repr (x - o)) i))
      (Real.sqrt_nonneg 2)
    have hmul' := mul_le_mul_of_nonneg_left (neg_le_abs ((b.repr (x - o)) i))
      (Real.sqrt_nonneg 2)
    have hi := h i
    cases s <;> simp only [signValue, Bool.false_eq_true,
      ite_false, ite_true, neg_one_mul, one_mul, one_pow] <;> linarith

private theorem contact_vertex_iff (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (x : Point d) (p : Fin d × Bool) :
    dist x (crossPolytopeVertex o b p) = 1 ↔
      Real.sqrt 2 * (signValue p.2 * (b.repr (x - o)) p.1) = ‖x - o‖ ^ 2 - 1 / 2 := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, dist_crossPolytopeVertex_sq]
  constructor <;> intro h <;> linarith

private theorem signPoint_norm_sq (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (s : Fin d → Bool) : ‖signPoint o b s - o‖ ^ 2 = (d : ℝ) * contactRadius d ^ 2 := by
  rw [norm_sq_eq_sum_coords b]
  simp only [signPoint_coord, mul_pow, signValue_sq, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Every sign point satisfies the separation requirement from the cross-polytope. -/
theorem signPoint_separated (hd : 0 < d) (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) (s : Fin d → Bool) :
    ∀ v ∈ crossPolytopeVertices o b, 1 ≤ dist (signPoint o b s) v := by
  have hc := (contactRadius_pos hd).le
  rw [sep_iff_coord, signPoint_norm_sq, (contactRadius_eq_iff hd hc).mp rfl]
  intro i
  rw [signPoint_coord, abs_mul, abs_of_nonneg hc]
  cases s i <;> simp [signValue]

/-- Every point separated from the vertex set makes at most one contact per axis.
In positive dimension, equality holds precisely at the sign points. -/
theorem crossPolytope_contact_classification (hd : 0 < d) (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) (x : Point d)
    (hsep : ∀ v ∈ crossPolytopeVertices o b, 1 ≤ dist x v) :
    crossPolytopeContactCount o b x ≤ d ∧
      (crossPolytopeContactCount o b x = d ↔ ∃ s, x = signPoint o b s) := by
  classical
  let L : Finset (Fin d × Bool) := Finset.univ.filter (fun p =>
    dist x (crossPolytopeVertex o b p) = 1)
  have hmem (p : Fin d × Bool) : p ∈ L ↔ dist x (crossPolytopeVertex o b p) = 1 := by
    simp [L]
  have hcount : crossPolytopeContactCount o b x = L.card := by
    rw [crossPolytopeContactCount, crossPolytopeVertices, Finset.filter_image,
      Finset.card_image_of_injective _ (crossPolytopeVertex_injective o b)]
  let a := fun i : Fin d => (b.repr (x - o)) i
  let g := ‖x - o‖ ^ 2 - 1 / 2
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hcoord (i : Fin d) : Real.sqrt 2 * |a i| ≤ g := (sep_iff_coord o b x).mp hsep i
  have hnorm : ‖x - o‖ ^ 2 = ∑ i, (a i) ^ 2 := norm_sq_eq_sum_coords b _
  have hcontact (i : Fin d) (t : Bool) :
      (i, t) ∈ L ↔ Real.sqrt 2 * (signValue t * a i) = g :=
    (hmem (i, t)).trans (contact_vertex_iff o b x (i, t))
  have hg (i : Fin d) : 0 ≤ g :=
    (mul_nonneg hsqrt.le (abs_nonneg _)).trans (hcoord i)
  have hboth (i : Fin d) (hp : (i, true) ∈ L) (hn : (i, false) ∈ L) : False := by
    have ep := (hcontact i true).mp hp
    have en := (hcontact i false).mp hn
    simp only [signValue, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul] at ep en
    have hz : g = 0 := by linarith
    have ha (j : Fin d) : a j = 0 := by
      have hj := hcoord j
      rw [hz] at hj
      exact abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hj hsqrt) (abs_nonneg _))
    have hg' : g = -(1 / 2) := by
      dsimp only [g]
      rw [hnorm]
      simp [ha]
    linarith
  have hinj : Set.InjOn Prod.fst (L : Set (Fin d × Bool)) := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht hij
    change i = j at hij
    subst j
    cases s <;> cases t
    · rfl
    · exact (hboth i ht hs).elim
    · exact (hboth i hs ht).elim
    · rfl
  rw [hcount, ← Finset.card_image_of_injOn hinj]
  refine ⟨by simpa using Finset.card_le_univ (L.image Prod.fst), ?_⟩
  have hfull_iff : (L.image Prod.fst).card = d ↔ L.image Prod.fst = Finset.univ := by
    simpa only [Fintype.card_fin] using (Finset.card_eq_iff_eq_univ (L.image Prod.fst))
  rw [hfull_iff]
  constructor
  · intro hfull
    have hall (i : Fin d) : ∃ t, (i, t) ∈ L := by
      have hi : i ∈ L.image Prod.fst := hfull ▸ Finset.mem_univ i
      obtain ⟨⟨j, t⟩, hj, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨t, hj⟩
    choose s hs using hall
    let r := g / Real.sqrt 2
    have hr : 0 ≤ r := div_nonneg (hg ⟨0, hd⟩) hsqrt.le
    have hsign (i : Fin d) : a i = signValue (s i) * r := by
      have he := (hcontact i (s i)).mp (hs i)
      have hr' : r * Real.sqrt 2 = g := div_mul_cancel₀ _ hsqrt.ne'
      have he' : signValue (s i) * a i = r :=
        mul_right_cancel₀ hsqrt.ne' (by linarith only [he, hr'])
      rw [← he', ← mul_assoc, ← pow_two, signValue_sq, one_mul]
    have hnorm' : ‖x - o‖ ^ 2 = (d : ℝ) * r ^ 2 := by
      rw [hnorm]
      simp only [hsign, mul_pow, signValue_sq, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hradius : r = contactRadius d := (contactRadius_eq_iff hd hr).mpr (by
      have hr' := div_mul_cancel₀ g hsqrt.ne'
      change r * Real.sqrt 2 = ‖x - o‖ ^ 2 - 1 / 2 at hr'
      rw [hnorm'] at hr'
      linarith)
    refine ⟨s, sub_left_injective (b := o) (b.repr.injective ?_)⟩
    ext i
    change a i = (b.repr (signPoint o b s - o)) i
    rw [hsign, hradius, signPoint_coord]
  · rintro ⟨s, rfl⟩
    apply Finset.eq_univ_of_forall
    intro i
    refine Finset.mem_image.mpr ⟨(i, s i), (hcontact i _).mpr ?_, rfl⟩
    change Real.sqrt 2 * (signValue (s i) * (b.repr (signPoint o b s - o)) i) =
      ‖signPoint o b s - o‖ ^ 2 - 1 / 2
    rw [signPoint_coord, ← mul_assoc (signValue (s i)), ← pow_two, signValue_sq, one_mul,
      signPoint_norm_sq, (contactRadius_eq_iff hd (contactRadius_pos hd).le).mp rfl]

/-- The two formulas for the Hamming threshold agree in positive dimensions. -/
theorem contactThreshold_mul (hd : 0 < d) :
    (4 * contactRadius d ^ 2) * contactThreshold d = 1 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hr : (Real.sqrt ((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have hc : contactRadius d * (Real.sqrt ((d : ℝ) + 1) - 1) = 1 / Real.sqrt 2 := by
    unfold contactRadius
    field_simp
    linarith only [hr]
  unfold contactThreshold
  calc
    4 * contactRadius d ^ 2 * ((Real.sqrt ((d : ℝ) + 1) - 1) ^ 2 / 2) =
        2 * (contactRadius d * (Real.sqrt ((d : ℝ) + 1) - 1)) ^ 2 := by ring
    _ = 1 := by rw [hc, div_pow, sqrt_two_sq]; norm_num

/-- Squared distances of sign points are proportional to their integer Hamming distances. -/
theorem signPoint_dist_sq (o : Point d) (b : OrthonormalBasis (Fin d) ℝ (Point d))
    (s t : Fin d → Bool) :
    dist (signPoint o b s) (signPoint o b t) ^ 2 =
      (4 * contactRadius d ^ 2) * (hammingDist s t : ℝ) := by
  let x := signPoint o b s - o
  let y := signPoint o b t - o
  have hsub : signPoint o b s - signPoint o b t = x - y := by dsimp [x, y]; abel
  have hcoord (i : Fin d) : ((b.repr (x - y)) i) ^ 2 =
      if s i ≠ t i then 4 * contactRadius d ^ 2 else 0 := by
    rw [map_sub, PiLp.sub_apply]
    change ((b.repr (signPoint o b s - o)) i - (b.repr (signPoint o b t - o)) i) ^ 2 = _
    rw [signPoint_coord, signPoint_coord]
    cases hs : s i <;> cases ht : t i <;> norm_num [signValue] <;> ring
  rw [dist_eq_norm, hsub, norm_sq_eq_sum_coords b, Finset.sum_congr rfl (fun i _ => hcoord i)]
  simp [Finset.sum_ite, hammingDist, nsmul_eq_mul, mul_comm]

/-- Unit separation is equivalent to meeting the Hamming threshold. -/
theorem signPoint_dist_ge_one_iff (hd : 0 < d) (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) (s t : Fin d → Bool) :
    1 ≤ dist (signPoint o b s) (signPoint o b t) ↔ contactThreshold d ≤ (hammingDist s t : ℝ) := by
  rw [← sq_le_sq₀ zero_le_one dist_nonneg, signPoint_dist_sq, one_pow, ← contactThreshold_mul hd]
  exact mul_le_mul_iff_right₀ (by positivity [contactRadius_pos hd])

/-- Contact holds precisely at the Hamming threshold. -/
theorem signPoint_dist_eq_one_iff (hd : 0 < d) (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) (s t : Fin d → Bool) :
    dist (signPoint o b s) (signPoint o b t) = 1 ↔ contactThreshold d = (hammingDist s t : ℝ) := by
  rw [← sq_eq_sq₀ dist_nonneg zero_le_one, signPoint_dist_sq, one_pow, ← contactThreshold_mul hd,
    mul_right_inj' (show 4 * contactRadius d ^ 2 ≠ 0 by positivity [contactRadius_pos hd])]
  exact eq_comm

/-- The only integral Hamming thresholds occur at `d = 4*m*(m+1)`,
and their exact values are `2*m^2`. -/
theorem contactThreshold_eq_natCast_iff (d k : ℕ) :
    contactThreshold d = (k : ℝ) ↔ ∃ m : ℕ, d = 4 * m * (m + 1) ∧ k = 2 * m ^ 2 := by
  have hsq : (Real.sqrt ((d : ℝ) + 1)) ^ 2 = (d : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have hone : 1 ≤ Real.sqrt ((d : ℝ) + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  constructor
  · intro hk
    unfold contactThreshold at hk
    let n : ℤ := (d : ℤ) + 2 - 2 * k
    have hn : (n : ℝ) = 2 * Real.sqrt ((d : ℝ) + 1) := by
      push_cast [n]
      nlinarith only [hk, hsq]
    have hn2R : (n : ℝ) ^ 2 = 4 * ((d : ℝ) + 1) := by rw [hn]; nlinarith only [hsq]
    have hn2 : n ^ 2 = 4 * ((d : ℤ) + 1) := by exact_mod_cast hn2R
    have hneven : Even n := by
      have he : Even (n * n) := by
        rw [← pow_two, hn2, Int.even_mul]
        exact Or.inl (by decide)
      exact (Int.even_mul.mp he).elim id id
    obtain ⟨r, hr⟩ := hneven
    have hrR : (r : ℝ) = Real.sqrt ((d : ℝ) + 1) := by
      rw [hr] at hn
      push_cast at hn
      linarith
    have hr2R : ((r : ℝ) - 1) ^ 2 = 2 * k := by rw [hrR]; linarith only [hk]
    have hr2 : (r - 1) ^ 2 = 2 * (k : ℤ) := by exact_mod_cast hr2R
    have hre : Even (r - 1) := by
      have he : Even ((r - 1) * (r - 1)) := by
        rw [← pow_two, hr2, Int.even_mul]
        exact Or.inl (by decide)
      exact (Int.even_mul.mp he).elim id id
    obtain ⟨j, hj⟩ := hre
    have hr_one : 1 ≤ r := by exact_mod_cast (show 1 ≤ (r : ℝ) by rw [hrR]; exact hone)
    have hj0 : 0 ≤ j := by omega
    let m := j.toNat
    have hm : (m : ℤ) = j := Int.toNat_of_nonneg hj0
    have hroot : Real.sqrt ((d : ℝ) + 1) = 2 * (m : ℝ) + 1 := by
      have h : r = 2 * (m : ℤ) + 1 := by omega
      exact hrR.symm.trans (by exact_mod_cast h)
    rw [hroot] at hsq hk
    refine ⟨m, ?_, ?_⟩
    · exact_mod_cast (show (d : ℝ) = 4 * (m : ℝ) * (m + 1) by nlinarith only [hsq])
    · exact_mod_cast (show (k : ℝ) = 2 * (m : ℝ) ^ 2 by nlinarith only [hk])
  · rintro ⟨m, rfl, rfl⟩
    have hdR : ((4 * m * (m + 1) : ℕ) : ℝ) + 1 = (2 * (m : ℝ) + 1) ^ 2 := by
      push_cast
      ring
    unfold contactThreshold
    rw [hdR, Real.sqrt_sq (by positivity)]
    push_cast
    ring

theorem contactThreshold_integral_iff_exceptional (d : ℕ) :
    (∃ k : ℕ, contactThreshold d = (k : ℝ)) ↔ Exceptional d := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨m, hm, _⟩ := (contactThreshold_eq_natCast_iff d k).mp hk
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨2 * m ^ 2, (contactThreshold_eq_natCast_iff d _).mpr ⟨m, hm, rfl⟩⟩

/-- A contact between any two points with full cross-polytope contact counts forces
an exceptional dimension. This applies to every pair in a full-contact family. -/
theorem exceptional_of_full_crossPolytope_contacts (hd : 0 < d) (o : Point d)
    (b : OrthonormalBasis (Fin d) ℝ (Point d)) {x y : Point d}
    (hx : ∀ v ∈ crossPolytopeVertices o b, 1 ≤ dist x v)
    (hy : ∀ v ∈ crossPolytopeVertices o b, 1 ≤ dist y v)
    (hxc : crossPolytopeContactCount o b x = d) (hyc : crossPolytopeContactCount o b y = d)
    (hxy : dist x y = 1) : Exceptional d := by
  obtain ⟨s, rfl⟩ := (crossPolytope_contact_classification hd o b x hx).2.mp hxc
  obtain ⟨t, rfl⟩ := (crossPolytope_contact_classification hd o b y hy).2.mp hyc
  exact (contactThreshold_integral_iff_exceptional d).mp
    ⟨hammingDist s t, (signPoint_dist_eq_one_iff hd o b s t).mp hxy⟩

end Erdos1084

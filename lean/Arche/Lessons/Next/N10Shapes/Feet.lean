import Arche.Lessons.Next.N10Shapes.Circles

/-!
# The sides of the triangle of the feet

The proof of `geo.shapes.feet`. The feet and their formula on the unit circle are those of
`geo.triangles.pedal`.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Feet
open Complex ComplexConjugate Triangles.Centres Triangles.SquareRoots Triangles.Pedal Circles
open scoped EuclideanGeometry

variable {a b c d e f o p : ℂ} {R : ℝ}

/-! ## Step 1: the difference of two feet -/

lemma foot_sub (a b c p : ℂ) : foot p c a - foot p b c = (a - b) * (1 - c * conj p) / 2 := by
  unfold foot; ring

/-- `|1 - c p̄| = |c - p|` on the unit circle. -/
lemma norm_factor (hc : ‖c‖ = 1) (p : ℂ) : ‖1 - c * conj p‖ = dist c p := by
  rw [dist_eq, show 1 - c * conj p = c * conj (c - p) by
    rw [map_sub, mul_sub, conj_unit hc], norm_mul, hc, one_mul, norm_conj]

/-- Step 1 for one side, with the change of scale. -/
lemma side (T : Triangle a b c) (C : IsCircumcircle a b c o R) (hd : IsFoot d p b c)
    (he : IsFoot e p c a) (hf : IsFoot f p a b) : dist d e = dist a b * dist p c / (2 * R) := by
  have hR := C.pos T
  obtain ⟨k, m, hk, hkR, -, h1, h2, h3, kd, ke, -⟩ := feet T C hd he hf
  have s : dist (k*d+m) (k*e+m) = dist (k*a+m) (k*b+m) * dist (k*c+m) (k*p+m) / 2 := by
    rw [dist_comm, dist_eq, ke, kd, foot_sub, norm_div, norm_mul, norm_factor h3, ← dist_eq]; norm_num
  rw [dist_sim, dist_sim, dist_sim, hkR, dist_comm c p] at s
  field_simp at s ⊢
  linear_combination s

/-- Step 1: part (a). -/
lemma sides (T : Triangle a b c) (C : IsCircumcircle a b c o R) (hd : IsFoot d p b c)
    (he : IsFoot e p c a) (hf : IsFoot f p a b) :
    dist e f = dist b c * dist p a / (2 * R) ∧ dist f d = dist c a * dist p b / (2 * R) ∧
      dist d e = dist a b * dist p c / (2 * R) :=
  ⟨side T.rot C.rot he hf hd, side T.rot.rot C.rot.rot hf hd he, side T C hd he hf⟩

/-! ## Step 2: the triangle inequality for the feet -/

lemma collinear_iff_dist (x y z : ℂ) : Collinear ℝ ({x, y, z} : Set ℂ) ↔
    dist y z = dist z x + dist x y ∨ dist z x = dist x y + dist y z ∨
      dist x y = dist y z + dist z x := by
  have w : ∀ x y z : ℂ, Wbtw ℝ x y z ↔ dist z x = dist x y + dist y z := by
    intro x y z; rw [← dist_add_dist_eq_iff, dist_comm z x, eq_comm]
  constructor
  · intro h
    rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact .inr (.inl ((w _ _ _).1 h))
    · exact .inr (.inr ((w _ _ _).1 h))
    · exact .inl ((w _ _ _).1 h)
  · rintro (h | h | h)
    · have := ((w z x y).2 h).collinear
      convert this using 1; ext t; simp; tauto
    · exact ((w x y z).2 h).collinear
    · have := ((w y z x).2 h).collinear
      convert this using 1; ext t; simp; tauto

/-- Step 2: part (b). -/
lemma ptolemy (T : Triangle a b c) (C : IsCircumcircle a b c o R) (p : ℂ) :
    (dist b c * dist p a ≤ dist c a * dist p b + dist a b * dist p c ∧
      dist c a * dist p b ≤ dist a b * dist p c + dist b c * dist p a ∧
      dist a b * dist p c ≤ dist b c * dist p a + dist c a * dist p b) ∧
    ((dist b c * dist p a = dist c a * dist p b + dist a b * dist p c ∨
      dist c a * dist p b = dist a b * dist p c + dist b c * dist p a ∨
      dist a b * dist p c = dist b c * dist p a + dist c a * dist p b) ↔ dist p o = R) := by
  have hR := C.pos T
  obtain ⟨d, hd, -⟩ := exists_foot T.rot.ne p
  obtain ⟨e, he, -⟩ := exists_foot T.rot.rot.ne p
  obtain ⟨f, hf, -⟩ := exists_foot T.ne p
  obtain ⟨s1, s2, s3⟩ := sides T C hd he hf
  -- the products are `2R` times the distances of the feet
  have R0 : 2 * R ≠ 0 := by positivity
  rw [eq_div_iff R0] at s1 s2 s3
  rw [← s1, ← s2, ← s3]
  have t1 := dist_triangle e d f
  have t2 := dist_triangle f e d
  have t3 := dist_triangle d f e
  rw [dist_comm e d, dist_comm d f] at t1
  rw [dist_comm f e, dist_comm e d] at t2
  rw [dist_comm d f, dist_comm f e] at t3
  refine ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
  have col := (pedal a b c o p d e f R T C hd he hf).2.2.2.2
  rw [dist_comm p o, ← col, collinear_iff_dist]
  simp only [← add_mul, mul_left_inj' R0]

/-! ## Step 3: the shape of the triangle of the feet -/

lemma shape_unit (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hca : c ≠ a) (hp : p ≠ b) :
    foot p a b - foot p b c ≠ 0 ∧
    conj ((foot p c a - foot p b c) / (foot p a b - foot p b c)) =
      (a - b) * (p - c) / ((a - c) * (p - b)) := by
  have a0 := unit_ne ha
  have b0 := unit_ne hb
  have c0 := unit_ne hc
  have fd : foot p a b - foot p b c = (a - c) * (1 - b * conj p) / 2 := by unfold foot; ring
  have ac : a - c ≠ 0 := sub_ne_zero.2 hca.symm
  have pb : p - b ≠ 0 := sub_ne_zero.2 hp
  have bp : b - p ≠ 0 := sub_ne_zero.2 hp.symm
  have n0 : 1 - b * conj p ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_factor hb]; exact dist_ne_zero.2 hp.symm
  refine ⟨by rw [fd]; exact div_ne_zero (mul_ne_zero ac n0) two_ne_zero, ?_⟩
  have q1 : conj ((a - b) / (a - c)) = (a - b) * c / ((a - c) * b) := by
    have ca : c - a ≠ 0 := sub_ne_zero.2 hca
    rw [map_div₀, map_sub, map_sub, conj_inv ha, conj_inv hb, conj_inv hc,
      show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp,
      show a⁻¹ - c⁻¹ = (c - a) / (a * c) by field_simp]
    field_simp; ring
  have q2 : conj ((1 - c * conj p) / (1 - b * conj p)) = (c - p) * b / ((b - p) * c) := by
    simp only [map_div₀, map_sub, map_one, map_mul, conj_conj]
    rw [conj_inv hb, conj_inv hc, show 1 - c⁻¹ * p = (c - p) / c by field_simp,
      show 1 - b⁻¹ * p = (b - p) / b by field_simp]
    field_simp
  have : (foot p c a - foot p b c) / (foot p a b - foot p b c) =
      (a - b) / (a - c) * ((1 - c * conj p) / (1 - b * conj p)) := by
    rw [foot_sub, fd]; field_simp
  rw [this, map_mul, q1, q2]
  field_simp; ring

/-- Step 3: part (c), for every triangle: both sides do not change in a similarity. -/
lemma shape (T : Triangle a b c) (C : IsCircumcircle a b c o R) (hd : IsFoot d p b c)
    (he : IsFoot e p c a) (hf : IsFoot f p a b) (hp : p ≠ b) :
    d ≠ f ∧ conj ((e - d) / (f - d)) = (a - b) * (p - c) / ((a - c) * (p - b)) := by
  obtain ⟨k, m, hk, -, -, h1, h2, h3, kd, ke, kf⟩ := feet T C hd he hf
  have T' := T.sim m hk
  have hp' : k * p + m ≠ k * b + m := fun h => hp (mul_left_cancel₀ hk (add_right_cancel h))
  obtain ⟨n0, s⟩ := shape_unit h1 h2 h3 T'.rot.rot.ne hp'
  rw [← kd, ← kf] at n0
  rw [← kd, ← ke, ← kf] at s
  have g : ∀ x y : ℂ, k * x + m - (k * y + m) = k * (x - y) := by intros; ring
  simp only [g] at s n0
  refine ⟨fun h => n0 (by rw [h, sub_self, mul_zero]), ?_⟩
  rw [mul_div_mul_left _ _ hk] at s
  rw [s]; field_simp

/-! ## Step 4: the distances from two sides -/

/-- Twice the area from two sides and the angle between them. -/
lemma area_sine (x y z : ℂ) : dist x y * dist y z * Real.sin (∠ x y z) = |det x y z| := by
  have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm (x - y) (z - y)
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, dist_comm y z, dist_eq, dist_eq, mul_comm, h,
    ← Real.sqrt_sq_eq_abs]
  congr 1
  simp only [Complex.inner, mul_re, conj_re, conj_im, det, sub_re, sub_im]
  ring

/-- The arrow from `p` to its foot on the line `x y` is a multiple of the normal of the line. -/
lemma arrow {x y : ℂ} (hd : IsFoot d p x y) (n : ℂ) :
    ((d - p) * conj n).re * dist x y ^ 2 =
      det x y p * ((y - x).im * n.re - (y - x).re * n.im) := by
  obtain ⟨⟨t, rfl⟩, h2⟩ := hd
  rw [dist_sq]
  simp only [mul_re, sub_re, sub_im, add_re, add_im, mul_im, ofReal_re, ofReal_im, conj_re, conj_im,
    det] at h2 ⊢
  linear_combination -((y.re - x.re) * n.re + (y.im - x.im) * n.im) * h2

/-- A point of the triangle is not on the other side of a side line. -/
lemma signs (h : p ∈ convexHull ℝ ({a, b, c} : Set ℂ)) :
    0 ≤ det b c p * det a b c ∧ 0 ≤ det c a p * det a b c := by
  have conv : Convex ℝ {p : ℂ | 0 ≤ det b c p * det a b c ∧ 0 ≤ det c a p * det a b c} := by
    rintro x ⟨x1, x2⟩ y ⟨y1, y2⟩ s t hs ht hst
    simp only [Set.mem_ofPred, real_smul]
    rw [det_affine _ _ _ _ _ _ hst, det_affine _ _ _ _ _ _ hst]
    constructor
    · linarith [mul_nonneg hs x1, mul_nonneg ht y1]
    · linarith [mul_nonneg hs x2, mul_nonneg ht y2]
  refine convexHull_min ?_ conv h
  have z : ∀ x y : ℂ, det x y x = 0 ∧ det x y y = 0 := by
    intro x y; simp [det, mul_comm]
  have S1 := det_rot a b c
  have S2 := (det_rot c a b).symm
  rintro x (rfl | rfl | rfl)
  · exact ⟨by rw [S1]; exact mul_self_nonneg _, by rw [(z _ _).2, zero_mul]⟩
  · exact ⟨by rw [(z _ _).1, zero_mul], by rw [S2]; exact mul_self_nonneg _⟩
  · exact ⟨by rw [(z _ _).2, zero_mul], by rw [(z _ _).1, zero_mul]⟩

/-- Step 4: part (d). -/
lemma weighted (T : Triangle a b c) (C : IsCircumcircle a b c o R)
    (h : p ∈ convexHull ℝ ({a, b, c} : Set ℂ)) :
    dist c a * lineDist p b c + dist b c * lineDist p c a ≤ dist a b * dist p c := by
  have hR := C.pos T
  have hA := dist_pos.2 T.rot.ne
  have hB := dist_pos.2 T.rot.rot.ne
  have hC := dist_pos.2 T.ne
  obtain ⟨d, hd, -⟩ := exists_foot T.rot.ne p
  obtain ⟨e, he, -⟩ := exists_foot T.rot.rot.ne p
  obtain ⟨f, hf, -⟩ := exists_foot T.ne p
  obtain ⟨g1, g2⟩ := signs h
  -- the unit vector from `a` towards `b`
  set n : ℂ := (b - a) / (dist a b : ℝ) with hn
  have n1 : ‖n‖ = 1 := by
    rw [hn, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hC, ← dist_eq, dist_comm,
      div_self hC.ne']
  have nr : n.re = (b.re - a.re) / dist a b := by rw [hn, div_ofReal_re, sub_re]
  have ni : n.im = (b.im - a.im) / dist a b := by rw [hn, div_ofReal_im, sub_im]
  -- the inner product of the arrow from `p` to `d` with `n`
  have i1 : ((d - p) * conj n).re = lineDist p b c * Real.sin (∠ a b c) := by
    have A := arrow hd n
    have S := area_sine a b c
    rw [lineDist_eq T.rot.ne]
    have : ((d - p) * conj n).re * dist b c ^ 2 * dist a b = |det b c p| * |det a b c| := by
      rw [A, ← abs_mul, abs_of_nonneg g1, nr, ni]
      simp only [det, sub_re, sub_im]; field_simp; ring
    rw [← S] at this
    field_simp
    have k : dist b c * dist a b ≠ 0 := by positivity
    apply mul_right_cancel₀ k
    linear_combination this
  -- the inner product of the arrow from `p` to `e` with `n`
  have i2 : ((e - p) * conj n).re = -(lineDist p c a * Real.sin (∠ b a c)) := by
    have A := arrow he n
    have S := area_sine b a c
    rw [show det b a c = -det a b c by simp only [det, sub_re, sub_im]; ring, abs_neg, dist_comm b a,
      dist_comm a c] at S
    rw [lineDist_eq T.rot.rot.ne]
    have : ((e - p) * conj n).re * dist c a ^ 2 * dist a b = -(|det c a p| * |det a b c|) := by
      rw [A, ← abs_mul, abs_of_nonneg g2, nr, ni]
      simp only [det, sub_re, sub_im]; field_simp; ring
    rw [← S] at this
    field_simp
    have k : dist c a * dist a b ≠ 0 := by positivity
    apply mul_right_cancel₀ k
    linear_combination this
  have le : ((d - e) * conj n).re ≤ dist d e := by
    refine (re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_conj, n1, mul_one, dist_eq]
  rw [show (d - e) * conj n = (d - p) * conj n - (e - p) * conj n by ring, sub_re, i1, i2,
    side T C hd he hf, le_div_iff₀ (by positivity)] at le
  -- the rule of the sines
  have s1 := sine_rule T C
  have s2 := sine_rule T.rot C.rot
  rw [EuclideanGeometry.angle_comm] at s2
  calc dist c a * lineDist p b c + dist b c * lineDist p c a =
      (lineDist p b c * Real.sin (∠ a b c) - -(lineDist p c a * Real.sin (∠ b a c))) * (2 * R) := by
        rw [s1, s2]; ring
    _ ≤ _ := le

/-- `geo.shapes.feet.proof`: (a), (b), (c), (d), for every triangle and every point `p`. Part (c) is
stated without the normalisation of the circumcircle, which it does not need. -/
theorem feet_sides (a b c o p d e f : ℂ) (R : ℝ) (T : Triangle a b c)
    (C : IsCircumcircle a b c o R) (hd : IsFoot d p b c) (he : IsFoot e p c a)
    (hf : IsFoot f p a b) :
    (dist e f = dist b c * dist p a / (2 * R) ∧ dist f d = dist c a * dist p b / (2 * R) ∧
      dist d e = dist a b * dist p c / (2 * R)) ∧
    ((dist b c * dist p a ≤ dist c a * dist p b + dist a b * dist p c ∧
      dist c a * dist p b ≤ dist a b * dist p c + dist b c * dist p a ∧
      dist a b * dist p c ≤ dist b c * dist p a + dist c a * dist p b) ∧
    ((dist b c * dist p a = dist c a * dist p b + dist a b * dist p c ∨
      dist c a * dist p b = dist a b * dist p c + dist b c * dist p a ∨
      dist a b * dist p c = dist b c * dist p a + dist c a * dist p b) ↔ dist p o = R)) ∧
    (p ≠ b → d ≠ f ∧ conj ((e - d) / (f - d)) = (a - b) * (p - c) / ((a - c) * (p - b))) ∧
    (p ∈ convexHull ℝ ({a, b, c} : Set ℂ) →
      dist c a * lineDist p b c + dist b c * lineDist p c a ≤ dist a b * dist p c) :=
  ⟨sides T C hd he hf, ptolemy T C p, shape T C hd he hf, weighted T C⟩

/-- The first remark of `geo.shapes.feet.proof`: for an equilateral triangle the distances from the
vertices satisfy the strict triangle inequalities, unless `p` is on the circumcircle, where the
longest is the sum of the two others. -/
theorem equilateral (T : Triangle a b c) (C : IsCircumcircle a b c o R) (E : Equilateral a b c)
    (p : ℂ) :
    (dist p o ≠ R → dist p a < dist p b + dist p c ∧ dist p b < dist p c + dist p a ∧
      dist p c < dist p a + dist p b) ∧
    (dist p o = R → dist p a = dist p b + dist p c ∨ dist p b = dist p c + dist p a ∨
      dist p c = dist p a + dist p b) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ptolemy T C p
  have hA := dist_pos.2 T.rot.ne
  rw [E.1, ← E.2] at h1 h2 h3 h4
  simp only [← mul_add] at h1 h2 h3 h4
  simp only [mul_right_inj' hA.ne'] at h4
  rw [mul_le_mul_iff_right₀ hA] at h1 h2 h3
  refine ⟨fun h => ?_, h4.2⟩
  rw [ne_eq, ← h4, not_or, not_or] at h
  exact ⟨lt_of_le_of_ne h1 h.1, lt_of_le_of_ne h2 h.2.1, lt_of_le_of_ne h3 h.2.2⟩

end Arche.Lessons.Next.N10Shapes.Feet

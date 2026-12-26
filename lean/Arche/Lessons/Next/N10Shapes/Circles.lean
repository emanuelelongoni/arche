import Arche.Lessons.Triangles.Simson
import Mathlib.Analysis.Complex.Angle

/-!
# Chords and arcs of the unit circle

The proofs of `geo.shapes.chords` and `geo.shapes.arcs`. The triangles, their circumcircles,
incentres and excentres are those of `geo.triangles.centres`.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.Circles
open Complex ComplexConjugate Triangles.Centres Triangles.SquareRoots Triangles.Simson
open scoped EuclideanGeometry

/-! ## Chords -/

/-- The segments `x y` and `z w` have the same direction: they are parallel or on one line. -/
def SameDirection (x y z w : ℂ) : Prop := ∃ t : ℝ, x - y = t * (z - w)

/-- The segments `x y` and `z w` are perpendicular. -/
def Perpendicular (x y z w : ℂ) : Prop := ((x - y) * conj (z - w)).re = 0

variable {a b c x y z w : ℂ}

/-- Step 1: on the unit circle the conjugate is the inverse. -/
lemma chord_quotient (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    (x - y) / conj (x - y) = -(x * y) := by
  have x0 := unit_ne hx
  have y0 := unit_ne hy
  have e : conj (x - y) = -((x - y) / (x * y)) := by
    rw [map_sub, conj_inv hx, conj_inv hy]; field_simp; ring
  have := sub_ne_zero.2 h
  rw [e]; field_simp

/-- Step 2: the quotient `q / q̄` for two chords. -/
lemma two_chords (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : x ≠ y)
    (k : z ≠ w) : (x - y) / (z - w) / conj ((x - y) / (z - w)) = x * y / (z * w) := by
  have e : (x - y) / (z - w) / conj ((x - y) / (z - w)) =
      (x - y) / conj (x - y) / ((z - w) / conj (z - w)) := by
    rw [map_div₀]
    have h1 := sub_ne_zero.2 h
    have h2 := sub_ne_zero.2 k
    have h3 : conj (x - y) ≠ 0 := (map_ne_zero _).2 h1
    have h4 : conj (z - w) ≠ 0 := (map_ne_zero _).2 h2
    field_simp
  rw [e, chord_quotient hx hy h, chord_quotient hz hw k, neg_div_neg_eq]

/-- Step 2: the same direction. -/
lemma sameDirection_iff (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : x ≠ y)
    (k : z ≠ w) : SameDirection x y z w ↔ x * y = z * w := by
  have h2 := sub_ne_zero.2 k
  have zw : z * w ≠ 0 := mul_ne_zero (unit_ne hz) (unit_ne hw)
  have q0 : (x - y) / (z - w) ≠ 0 := div_ne_zero (sub_ne_zero.2 h) h2
  have q1 : conj ((x - y) / (z - w)) ≠ 0 := (map_ne_zero _).2 q0
  have real : SameDirection x y z w ↔ conj ((x - y) / (z - w)) = (x - y) / (z - w) := by
    rw [conj_eq_iff_real]
    exact exists_congr fun t => (div_eq_iff h2).symm
  rw [real, eq_comm, ← div_eq_one_iff_eq q1, two_chords hx hy hz hw h k, div_eq_one_iff_eq zw]

/-- Step 2: perpendicular chords. -/
lemma perpendicular_iff (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : x ≠ y)
    (k : z ≠ w) : Perpendicular x y z w ↔ x * y = -(z * w) := by
  have h2 := sub_ne_zero.2 k
  have h2' : conj (z - w) ≠ 0 := (map_ne_zero _).2 h2
  have zw : z * w ≠ 0 := mul_ne_zero (unit_ne hz) (unit_ne hw)
  have q0 : (x - y) / (z - w) ≠ 0 := div_ne_zero (sub_ne_zero.2 h) h2
  have q1 : conj ((x - y) / (z - w)) ≠ 0 := (map_ne_zero _).2 q0
  -- `q` is a real multiple of `i` exactly if its conjugate is `-q`
  have imag : Perpendicular x y z w ↔ (x - y) / (z - w) = -conj ((x - y) / (z - w)) := by
    have e : (((x - y) * conj (z - w)).re : ℂ) =
        ((x - y) / (z - w) + conj ((x - y) / (z - w))) * ((z - w) * conj (z - w)) / 2 := by
      rw [re_eq_add_conj, map_mul, conj_conj, map_div₀]; field_simp
    rw [Perpendicular, ← ofReal_eq_zero, e, div_eq_zero_iff, or_iff_left two_ne_zero, mul_eq_zero,
      or_iff_left (mul_ne_zero h2 h2'), add_eq_zero_iff_eq_neg]
  rw [imag, ← neg_one_mul, ← div_eq_iff q1, two_chords hx hy hz hw h k, div_eq_iff zw, neg_one_mul]

/-- Step 3: the double angle at a point of the circle. -/
lemma double_angle (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b) (hca : c ≠ a)
    {θ : ℝ} (hθ : (c - a) / (b - a) = ‖(c - a) / (b - a)‖ * exp (θ * I)) :
    exp (2 * θ * I) = c / b := by
  have n0 : (‖(c - a) / (b - a)‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (div_ne_zero (sub_ne_zero.2 hca) (sub_ne_zero.2 hab.symm))
  have e := two_chords hc ha hb ha hca hab.symm
  have h1 : (c - a) / (b - a) / conj ((c - a) / (b - a)) = exp (2 * θ * I) := by
    rw [hθ]
    simp only [map_mul, conj_ofReal, ← exp_conj, conj_I]
    rw [mul_div_mul_left _ _ n0, ← exp_sub]; congr 1; ring
  rw [← h1, e]
  have := unit_ne ha; have := unit_ne hb
  field_simp

lemma polar (q : ℂ) : q = ‖q‖ * exp (q.arg * I) := (norm_mul_exp_arg_mul_I q).symm

/-- `|e^{iφ} - 1|² = 2 - 2 cos φ`. -/
lemma norm_exp_sub_one (φ : ℝ) : ‖exp (φ * I) - 1‖ ^ 2 = 2 - 2 * Real.cos φ := by
  rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  simp only [one_re, one_im]
  linear_combination Real.sin_sq_add_cos_sq φ

/-- Step 4 in the first scale. -/
lemma sine_unit (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b) (hca : c ≠ a) :
    dist b c = 2 * Real.sin (∠ b a c) := by
  have q0 := sub_ne_zero.2 hab.symm
  have q1 := sub_ne_zero.2 hca
  set θ := ((c - a) / (b - a)).arg with hθ
  -- the angle of the triangle is `θ` or `-θ`
  have A : ∠ b a c = |θ| := by
    rw [EuclideanGeometry.angle_comm, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      angle_eq_abs_arg q1 q0]
  have d := double_angle ha hb hc hab hca (polar _)
  rw [← hθ] at d
  have b0 := unit_ne hb
  have k : dist b c ^ 2 = (2 * Real.sin |θ|) ^ 2 := by
    calc dist b c ^ 2 = ‖c / b - 1‖ ^ 2 := by
          rw [dist_comm, dist_eq, show c - b = (c / b - 1) * b by field_simp, norm_mul, hb, mul_one]
      _ = 2 - 2 * Real.cos (2 * θ) := by
          rw [← d, ← norm_exp_sub_one]; push_cast; rfl
      _ = (2 * Real.sin |θ|) ^ 2 := by
          rw [Real.cos_two_mul]
          rcases abs_choice θ with h | h <;> rw [h] <;> try rw [Real.sin_neg]
          all_goals linear_combination -4 * Real.sin_sq_add_cos_sq θ
  have s : 0 ≤ Real.sin |θ| := by
    rw [← A]; exact Real.sin_nonneg_of_nonneg_of_le_pi (EuclideanGeometry.angle_nonneg _ _ _)
      (EuclideanGeometry.angle_le_pi _ _ _)
  rw [A]
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).1 k

/-- Step 4: the change of scale. -/
lemma sine_rule {o : ℂ} {R : ℝ} (T : Triangle a b c) (C : IsCircumcircle a b c o R) :
    dist b c = 2 * R * Real.sin (∠ b a c) := by
  have hR := C.pos T
  obtain ⟨k, m, hk, hkR, -, h1, h2, h3⟩ := normalise T C
  have T' := T.sim m hk
  have e := sine_unit h1 h2 h3 T'.ne T'.rot.rot.ne
  have A : ∠ (k * b + m) (k * a + m) (k * c + m) = ∠ b a c := by
    simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_add_right_eq_sub, ← mul_sub]
    exact angle_mul_left hk _ _
  rw [A, dist_sim, hkR] at e
  field_simp at e
  linear_combination e

/-- `geo.shapes.chords.proof`. (a) The direction of a chord, parallel and perpendicular chords.
(b) For every argument `θ` of `(c - a)/(b - a)` the number `2θ` is an argument of `c/b`; so `θ` is
half of any argument of `c/b`, up to half turns. (c) The three sides of a triangle. -/
theorem chords :
    (∀ x y z w : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → ‖w‖ = 1 → x ≠ y → z ≠ w →
      (x - y) / conj (x - y) = -(x * y) ∧ (SameDirection x y z w ↔ x * y = z * w) ∧
      (Perpendicular x y z w ↔ x * y = -(z * w))) ∧
    (∀ a b c : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → a ≠ b → b ≠ c → c ≠ a → ∀ θ : ℝ,
      (c - a) / (b - a) = ‖(c - a) / (b - a)‖ * exp (θ * I) →
      exp (2 * θ * I) = c / b ∧
      ∀ φ : ℝ, c / b = exp (φ * I) → ∃ n : ℤ, θ = φ / 2 + n * Real.pi) ∧
    (∀ (a b c o : ℂ) (R : ℝ), Triangle a b c → IsCircumcircle a b c o R →
      dist b c = 2 * R * Real.sin (∠ b a c) ∧ dist c a = 2 * R * Real.sin (∠ c b a) ∧
      dist a b = 2 * R * Real.sin (∠ a c b)) := by
  refine ⟨fun x y z w hx hy hz hw h k => ⟨chord_quotient hx hy h,
    sameDirection_iff hx hy hz hw h k, perpendicular_iff hx hy hz hw h k⟩, ?_,
    fun a b c o R T C => ⟨sine_rule T C, sine_rule T.rot C.rot, sine_rule T.rot.rot C.rot.rot⟩⟩
  intro a b c ha hb hc hab _ hca θ hθ
  have d := double_angle ha hb hc hab hca hθ
  refine ⟨d, fun φ hφ => ?_⟩
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (d.trans hφ)
  refine ⟨n, ?_⟩
  have : ((2 * θ : ℝ) : ℂ) = ((φ + n * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ I_ne_zero
    push_cast; linear_combination hn
  have : 2 * θ = φ + n * (2 * Real.pi) := by exact_mod_cast this
  linarith

/-! ## Arcs -/

/-- The point of the unit circle at the angle `t`. -/
def e (t : ℝ) : ℂ := exp (t * I)

/-- `m` is the midpoint of the arc of the unit circle between `b` and `c` that does not contain
`a`: the arc is `e t` for `β ≤ t ≤ γ`, its ends are `b` and `c` in one of the two orders, and its
midpoint belongs to the mean of `β` and `γ`. -/
def IsArcMid (a b c m : ℂ) : Prop := ∃ β γ : ℝ, β < γ ∧ γ < β + 2 * Real.pi ∧
  ((b = e β ∧ c = e γ) ∨ (c = e β ∧ b = e γ)) ∧ (∀ t ∈ Set.Icc β γ, e t ≠ a) ∧
  m = e ((β + γ) / 2)

/-- The line through `a` and `m` bisects the angle at `a`: the ray from `a` through `m` runs between
the rays through `b` and `c`, and the angles on its two sides are equal. -/
def Bisects (a b c m : ℂ) : Prop :=
  (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ m - a = s * (b - a) + t * (c - a)) ∧ ∠ b a m = ∠ m a c

lemma IsArcMid.swap {m : ℂ} (h : IsArcMid a b c m) : IsArcMid a c b m := by
  obtain ⟨β, γ, h1, h2, h3, h4⟩ := h
  exact ⟨β, γ, h1, h2, h3.symm, h4⟩

lemma Bisects.swap {m : ℂ} (h : Bisects a b c m) : Bisects a c b m := by
  obtain ⟨⟨s, t, hs, ht, h1⟩, h2⟩ := h
  refine ⟨⟨t, s, ht, hs, by rw [h1]; ring⟩, ?_⟩
  rw [EuclideanGeometry.angle_comm, ← h2, EuclideanGeometry.angle_comm]

@[simp] lemma norm_e (t : ℝ) : ‖e t‖ = 1 := norm_exp_ofReal_mul_I t

lemma e_add (s t : ℝ) : e (s + t) = e s * e t := by
  rw [e, e, e, ← exp_add]; congr 1; push_cast; ring

lemma e_two_pi (t : ℝ) : e (t + 2 * Real.pi) = e t := by
  rw [e_add, show e (2 * Real.pi) = 1 by rw [e]; push_cast; exact exp_two_pi_mul_I, mul_one]

lemma re_e (s t : ℝ) : (e s * conj (e t)).re = Real.cos (s - t) := by
  rw [e, e, ← exp_conj, ← exp_add, ← exp_ofReal_mul_I_re]
  congr 2; simp; ring

lemma exists_e {z : ℂ} (hz : ‖z‖ = 1) (α : ℝ) : ∃ t, α < t ∧ t ≤ α + 2 * Real.pi ∧ z = e t := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos α z.arg
  refine ⟨_, h.1, h.2, ?_⟩
  have k := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos α z.arg
  have hp : z = e z.arg := by
    have := polar z; rw [hz, ofReal_one, one_mul] at this; exact this
  nth_rewrite 1 [hp]
  rw [e, e, exp_eq_exp_iff_exists_int]
  refine ⟨toIocDiv Real.two_pi_pos α z.arg, ?_⟩
  nth_rewrite 1 [← k]
  rw [zsmul_eq_mul]; push_cast; ring

/-- The midpoint of the arc is a square root of `b c`, and it is farther from `a` than from `b`. -/
lemma IsArcMid.facts {m : ℂ} (ha : ‖a‖ = 1) (h : IsArcMid a b c m) :
    m ^ 2 = b * c ∧ (a * conj m).re < (b * conj m).re := by
  obtain ⟨β, γ, h1, h2, h3, h4, rfl⟩ := h
  have sq : e ((β + γ) / 2) ^ 2 = e β * e γ := by
    rw [pow_two, ← e_add, ← e_add]; congr 1; ring
  constructor
  · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sq
    · rw [sq, mul_comm]
  · obtain ⟨t, t1, t2, rfl⟩ := exists_e ha ((β + γ) / 2 - Real.pi)
    have hb : (b * conj (e ((β + γ) / 2))).re = Real.cos ((γ - β) / 2) := by
      rcases h3 with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · rw [re_e, ← Real.cos_neg]; congr 1; ring
      · rw [re_e]; congr 1; ring
    rw [hb, re_e, ← Real.cos_abs (t - _)]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith)
    · rw [abs_le]; constructor <;> linarith
    · by_contra hc
      rw [not_lt, abs_le] at hc
      exact h4 t ⟨by linarith [hc.1], by linarith [hc.2]⟩ rfl

lemma IsArcMid.unique {m n : ℂ} (ha : ‖a‖ = 1) (hm : IsArcMid a b c m) (hn : IsArcMid a b c n) :
    m = n := by
  obtain ⟨h1, h2⟩ := hm.facts ha
  obtain ⟨h3, h4⟩ := hn.facts ha
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h1.trans h3.symm) with h | h
  · exact h
  · rw [h] at h2; simp only [map_neg, mul_neg, neg_re] at h2; linarith

/-- The midpoint in the ordered situation. -/
lemma arcMid_e {α β γ : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ < α + 2 * Real.pi) :
    IsArcMid (e α) (e β) (e γ) (e ((β + γ) / 2)) := by
  refine ⟨β, γ, h2, by linarith, .inl ⟨rfl, rfl⟩, ?_, rfl⟩
  rintro t ⟨t1, t2⟩ h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have : (t : ℂ) = ((α + n * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ I_ne_zero; push_cast; linear_combination hn
  have ht : t = α + n * (2 * Real.pi) := by exact_mod_cast this
  have hπ := Real.pi_pos
  have n0 : (0 : ℝ) < n := by
    by_contra hc; nlinarith
  have n1 : (n : ℝ) < 1 := by
    by_contra hc; nlinarith
  have : 0 < n := by exact_mod_cast n0
  have : n < 1 := by exact_mod_cast n1
  omega

/-- Three points in the order of their angles are in the positive orientation. -/
lemma det_e (α β γ : ℝ) : det (e α) (e β) (e γ) =
    4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((β - α) / 2 + (γ - β) / 2) := by
  have h : det (e α) (e β) (e γ) = Real.sin (2 * ((β - α) / 2)) + Real.sin (2 * ((γ - β) / 2)) -
      Real.sin (2 * ((β - α) / 2 + (γ - β) / 2)) := by
    rw [show 2 * ((β - α) / 2) = β - α by ring, show 2 * ((γ - β) / 2) = γ - β by ring,
      show 2 * ((β - α) / 2 + (γ - β) / 2) = γ - α by ring]
    simp only [Real.sin_sub, det, e, sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  rw [h]
  generalize (β - α) / 2 = p
  generalize (γ - β) / 2 = q
  simp only [Real.sin_two_mul, Real.sin_add, Real.cos_add]
  linear_combination (-2 * Real.sin p * Real.cos p) * Real.sin_sq_add_cos_sq q -
    2 * Real.sin q * Real.cos q * Real.sin_sq_add_cos_sq p

lemma det_pos {α β γ : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ < α + 2 * Real.pi) :
    0 < det (e α) (e β) (e γ) := by
  rw [det_e]
  have := Real.sin_pos_of_pos_of_lt_pi (x := (β - α) / 2) (by linarith) (by linarith)
  have := Real.sin_pos_of_pos_of_lt_pi (x := (γ - β) / 2) (by linarith) (by linarith)
  have := Real.sin_pos_of_pos_of_lt_pi (x := (β - α) / 2 + (γ - β) / 2) (by linarith) (by linarith)
  positivity

/-- The angle from the ray through `y` to the ray through `z`, seen from `x`, is between `0` and
`π` if `x`, `y`, `z` are in the positive orientation. -/
lemma arg_mem (h : 0 < det x y z) :
    0 < ((z - x) / (y - x)).arg ∧ ((z - x) / (y - x)).arg < Real.pi := by
  have hy : y - x ≠ 0 := by intro h0; simp [det, sub_eq_zero.1 h0] at h
  have n : 0 < normSq (y - x) := normSq_pos.2 hy
  have im : 0 < ((z - x) / (y - x)).im := by
    have : ((z - x) / (y - x)).im = det x y z / normSq (y - x) := by
      rw [div_im, det]; ring
    rw [this]; positivity
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 im.le) fun h0 => ?_, lt_of_le_of_ne (arg_le_pi _) fun h0 => ?_⟩
  · exact im.ne' (arg_eq_zero_iff.1 h0.symm).2
  · exact im.ne' (arg_eq_pi_iff.1 h0).2

/-- Step 2: the line from a vertex to the midpoint of the opposite arc bisects the angle. -/
lemma bisects_e {α β γ : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ < α + 2 * Real.pi) :
    Bisects (e α) (e β) (e γ) (e ((β + γ) / 2)) := by
  have D := det_pos h1 h2 h3
  have D1 := det_pos (α := α) (β := β) (γ := (β + γ) / 2) h1 (by linarith) (by linarith)
  have D2 := det_pos (α := α) (β := (β + γ) / 2) (γ := γ) (by linarith) (by linarith) h3
  have msq : e ((β + γ) / 2) ^ 2 = e β * e γ := by
    rw [pow_two, ← e_add, ← e_add]; congr 1; ring
  have na := norm_e α
  have nb := norm_e β
  have nc := norm_e γ
  have nm := norm_e ((β + γ) / 2)
  generalize e ((β + γ) / 2) = m at *
  generalize e α = a at *
  generalize e β = b at *
  generalize e γ = c at *
  have ne : ∀ {y z : ℂ}, 0 < det a y z → a ≠ y ∧ z ≠ a := by
    intro y z h
    constructor <;> rintro rfl <;> simp [det, mul_comm] at h
  obtain ⟨hab, hma⟩ := ne D1
  obtain ⟨ham, hca⟩ := ne D2
  constructor
  · -- the ray to `m` runs between the other two
    refine ⟨det a m c / det a b c, det a b m / det a b c, div_pos D2 D, div_pos D1 D, ?_⟩
    have D' : (det a b c : ℂ) ≠ 0 := by exact_mod_cast D.ne'
    apply mul_left_cancel₀ D'
    push_cast
    field_simp
    apply Complex.ext <;> simp [det] <;> ring
  · -- the angles `θ` and `θ'` have the same double
    obtain ⟨t1, t2⟩ := arg_mem D1
    obtain ⟨s1, s2⟩ := arg_mem D2
    have d1 := double_angle na nb nm hab hma (polar _)
    have d2 := double_angle na nm nc ham hca (polar _)
    set θ := ((m - a) / (b - a)).arg
    set θ' := ((c - a) / (m - a)).arg
    have b0 := unit_ne nb
    have m0 := unit_ne nm
    have : exp (2 * θ * I) = exp (2 * θ' * I) := by
      rw [d1, d2, div_eq_div_iff b0 m0, ← pow_two, msq, mul_comm]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 this
    have : (θ : ℂ) = ((θ' + n * Real.pi : ℝ) : ℂ) := by
      apply mul_right_cancel₀ I_ne_zero; push_cast; linear_combination hn / 2
    have hn : θ = θ' + n * Real.pi := by exact_mod_cast this
    have hπ := Real.pi_pos
    have n0 : (-1 : ℝ) < n := by by_contra hc; nlinarith
    have n1 : (n : ℝ) < 1 := by by_contra hc; nlinarith
    have : -1 < n := by exact_mod_cast n0
    have : n < 1 := by exact_mod_cast n1
    obtain rfl : n = 0 := by omega
    have hθ : θ = θ' := by simpa using hn
    have q1 := sub_ne_zero.2 hab.symm
    have q2 := sub_ne_zero.2 hma
    have q3 := sub_ne_zero.2 hca
    rw [EuclideanGeometry.angle_comm, EuclideanGeometry.angle_comm m a c, EuclideanGeometry.angle,
      EuclideanGeometry.angle]
    simp only [vsub_eq_sub]
    rw [angle_eq_abs_arg q2 q1, angle_eq_abs_arg q3 q2]
    exact congrArg abs hθ

/-- What steps 1 and 2 give for the three midpoints. -/
def Roots (a b c ma mb mc : ℂ) : Prop :=
  (∃ u v w : ℂ, u ^ 2 = a ∧ v ^ 2 = b ∧ w ^ 2 = c ∧ ma = -(v * w) ∧ mb = -(w * u) ∧
    mc = -(u * v)) ∧ Bisects a b c ma ∧ Bisects b c a mb ∧ Bisects c a b mc

lemma Roots.swap {ma mb mc : ℂ} (h : Roots a c b ma mc mb) : Roots a b c ma mb mc := by
  obtain ⟨⟨u, v, w, h1, h2, h3, h4, h5, h6⟩, k1, k2, k3⟩ := h
  exact ⟨⟨u, w, v, h1, h3, h2, by rw [h4]; ring, by rw [h6]; ring, by rw [h5]; ring⟩, k1.swap,
    k3.swap, k2.swap⟩

/-- Steps 1 and 2 if the vertices are in the order of their angles. -/
lemma roots_e {α β γ : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ < α + 2 * Real.pi) :
    ∃ ma mb mc, (IsArcMid (e α) (e β) (e γ) ma ∧ IsArcMid (e β) (e γ) (e α) mb ∧
      IsArcMid (e γ) (e α) (e β) mc) ∧ Roots (e α) (e β) (e γ) ma mb mc := by
  have A2 : e (α + 2 * Real.pi) = e α := e_two_pi α
  have B2 : e (β + 2 * Real.pi) = e β := e_two_pi β
  have m2 := arcMid_e h2 h3 (by linarith)
  have m3 := arcMid_e h3 (show α + 2 * Real.pi < β + 2 * Real.pi by linarith) (by linarith)
  have b2 := bisects_e h2 h3 (by linarith)
  have b3 := bisects_e h3 (show α + 2 * Real.pi < β + 2 * Real.pi by linarith) (by linarith)
  rw [A2] at m2 b2
  rw [A2, B2] at m3 b3
  refine ⟨_, _, _, ⟨arcMid_e h1 h2 h3, m2, m3⟩, ⟨e (α / 2), -e (β / 2), e (γ / 2), ?_, ?_, ?_, ?_, ?_,
    ?_⟩, bisects_e h1 h2 h3, b2, b3⟩
  · rw [pow_two, ← e_add]; congr 1; ring
  · rw [neg_sq, pow_two, ← e_add]; congr 1; ring
  · rw [pow_two, ← e_add]; congr 1; ring
  · rw [neg_mul, neg_neg, ← e_add]; congr 1; ring
  · have : e Real.pi = -1 := by rw [e]; exact exp_pi_mul_I
    rw [show (γ + (α + 2 * Real.pi)) / 2 = γ / 2 + α / 2 + Real.pi by ring, e_add, e_add, this]; ring
  · rw [show (α + 2 * Real.pi + (β + 2 * Real.pi)) / 2 = α / 2 + β / 2 + 2 * Real.pi by ring,
      e_two_pi, e_add]; ring

/-- Steps 1 and 2: the claim does not change if two of the letters are exchanged, so the vertices
may be taken in the order of their angles. -/
lemma step12 (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) : ∃ ma mb mc, (IsArcMid a b c ma ∧ IsArcMid b c a mb ∧ IsArcMid c a b mc) ∧
      Roots a b c ma mb mc := by
  obtain ⟨α, -, -, rfl⟩ := exists_e ha 0
  obtain ⟨β, b1, b2, rfl⟩ := exists_e hb α
  obtain ⟨γ, c1, c2, rfl⟩ := exists_e hc α
  have b3 : β < α + 2 * Real.pi :=
    lt_of_le_of_ne b2 (by rintro rfl; exact hab (e_two_pi α).symm)
  have c3 : γ < α + 2 * Real.pi :=
    lt_of_le_of_ne c2 (by rintro rfl; exact hca (e_two_pi α))
  rcases lt_trichotomy β γ with h | h | h
  · exact roots_e b1 h c3
  · exact absurd (congrArg e h) hbc
  · obtain ⟨ma, mc, mb, ⟨h1, h2, h3⟩, k⟩ := roots_e c1 h b3
    exact ⟨ma, mb, mc, ⟨h1.swap, h3.swap, h2.swap⟩, k.swap⟩

/-- `geo.triangles.centres`: the bisector of the angle at `a` contains the incentre. -/
lemma incentre_on_bisector (T : Triangle a b c) {m i : ℂ} {r : ℝ} (B : Bisects a b c m)
    (hi : IsIncentre a b c i r) : i ∈ line a m := by
  obtain ⟨⟨s, t, hs, ht, hm⟩, hA⟩ := B
  have hP : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 T.ne.symm)
  have hQ : 0 < ‖c - a‖ := norm_pos_iff.2 (sub_ne_zero.2 T.rot.rot.ne)
  have P2 : ‖b - a‖ ^ 2 = (b - a).re ^ 2 + (b - a).im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have Q2 : ‖c - a‖ ^ 2 = (c - a).re ^ 2 + (c - a).im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have hd := triangle_iff.1 T
  have hm0 : m - a ≠ 0 := by
    intro h0
    rw [hm] at h0
    have h1 := congrArg re h0
    have h2 := congrArg im h0
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, zero_re, zero_im] at h1 h2
    have : s * det a b c = 0 := by unfold det; linear_combination (c - a).im * h1 - (c - a).re * h2
    exact (mul_ne_zero hs.ne' hd) this
  have hM : 0 < ‖m - a‖ := norm_pos_iff.2 hm0
  -- equal angles have equal cosines
  have cs := congrArg Real.cos hA
  simp only [EuclideanGeometry.angle, vsub_eq_sub, InnerProductGeometry.cos_angle] at cs
  rw [div_eq_div_iff (by positivity) (by positivity)] at cs
  set P := ‖b - a‖
  set Q := ‖c - a‖
  set D := (b - a).re * (c - a).re + (b - a).im * (c - a).im with hD
  have i1 : inner ℝ (b - a) (m - a) = s * P ^ 2 + t * D := by
    rw [hm, P2, hD, Complex.inner]
    simp only [mul_re, mul_im, conj_re, conj_im, add_re, add_im, ofReal_re, ofReal_im]; ring
  have i2 : inner ℝ (m - a) (c - a) = s * D + t * Q ^ 2 := by
    rw [hm, Q2, hD, Complex.inner]
    simp only [mul_re, conj_re, conj_im, map_add, map_mul, conj_ofReal, add_re, add_im,
      mul_im, ofReal_re, ofReal_im]; ring
  rw [i1, i2] at cs
  have key : (s * P - t * Q) * (P * Q - D) = 0 := by
    apply mul_left_cancel₀ hM.ne'; linear_combination cs
  have hPQ : P * Q - D ≠ 0 := by
    intro h0
    apply pow_ne_zero 2 hd
    have : det a b c ^ 2 = P ^ 2 * Q ^ 2 - D ^ 2 := by rw [P2, Q2, hD]; unfold det; ring
    rw [this]; linear_combination (P * Q + D) * h0
  have st : s * P = t * Q := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hPQ)
  -- both `m - a` and `i - a` are multiples of the sum of the two unit vectors
  have hi' := ((incentre_iff T i r).1 hi).1
  rw [dist_comm a b, dist_eq c a, dist_eq b a] at hi'
  change i = ((dist b c : ℝ) * a + (Q : ℝ) * b + (P : ℝ) * c) / ((dist b c + Q + P : ℝ) : ℂ) at hi'
  have hA0 : 0 < dist b c := dist_pos.2 T.rot.ne
  have hK : ((dist b c + Q + P : ℝ) : ℂ) ≠ 0 := by
    have : 0 < dist b c + Q + P := by positivity
    exact_mod_cast this.ne'
  have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have stc : (s : ℂ) * P = t * Q := by exact_mod_cast st
  refine ⟨P / (t * (dist b c + Q + P)), ?_⟩
  rw [hm, hi']
  push_cast at hK ⊢
  field_simp
  linear_combination (a - b) * stc

/-- Steps 3 and 4: a point of a line through `m` is on the altitude if the line is perpendicular to
the opposite side. -/
lemma on_altitude {i m : ℂ} (h : i ∈ line a m) (p : Perpendicular a m x y) :
    ((i - m) * conj (y - x)).re = 0 := by
  obtain ⟨t, rfl⟩ := h
  have : (a + t * (m - a) - m) * conj (y - x) = ((t - 1 : ℝ) : ℂ) * ((a - m) * conj (x - y)) := by
    simp only [map_sub]; push_cast; ring
  rw [this, re_ofReal_mul, p, mul_zero]

/-- Step 6, from `geo.triangles.centres`: the excentre opposite `a` is on the exterior bisectors at
`b` and at `c`, the perpendiculars to the lines from there to the incentre. -/
lemma exterior (T : Triangle a b c) {i j : ℂ} {r s : ℝ} (hi : IsIncentre a b c i r)
    (hj : IsExcentre a b c j s) :
    ((j - b) * conj (i - b)).re = 0 ∧ ((j - c) * conj (i - c)).re = 0 := by
  have hi' := ((incentre_iff T i r).1 hi).1
  have hj' := ((excentre_iff T j s).1 hj).1
  have hA : 0 < dist b c := dist_pos.2 T.rot.ne
  have hB := dist_pos.2 T.rot.rot.ne
  have hC := dist_pos.2 T.ne
  have K : 0 < dist b c + dist c a + dist a b := by positivity
  have K' : 0 < -dist b c + dist c a + dist a b := by linarith [strict T]
  have k0 : ((dist b c + dist c a + dist a b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast K.ne'
  have k0' : ((-dist b c + dist c a + dist a b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast K'.ne'
  have sA := dist_sq b c
  have sB := dist_sq c a
  have sC := dist_sq a b
  generalize dist b c = A at *
  generalize dist c a = B at *
  generalize dist a b = C at *
  have gen : ∀ {p d x y : ℂ} {k k' m n : ℝ}, k ≠ 0 → k' ≠ 0 → (k : ℂ) * p = m * x + n * y →
      (k' : ℂ) * d = -m * x + n * y → n ^ 2 * (y.re ^ 2 + y.im ^ 2) = m ^ 2 * (x.re ^ 2 + x.im ^ 2) →
      (d * conj p).re = 0 := by
    intro p d x y k k' m n hk hk' h1 h2 h3
    have : ((k' * k : ℝ) : ℂ) * (d * conj p) =
        (-m * x + n * y) * conj ((m : ℂ) * x + n * y) := by
      rw [← h1, ← h2]; simp only [map_mul, conj_ofReal]; push_cast; ring
    have := congrArg re this
    rw [re_ofReal_mul] at this
    apply (mul_eq_zero.1 (this.trans _)).resolve_left (mul_ne_zero hk' hk)
    simp only [map_add, map_mul, conj_ofReal, mul_re, add_re, add_im, neg_re, neg_im, ofReal_re,
      ofReal_im, conj_re, conj_im, mul_im]
    linear_combination h3
  constructor
  · refine gen (x := a - b) (y := c - b) (m := A) (n := C) K.ne' K'.ne' ?_ ?_ ?_
    · rw [hi']; field_simp; push_cast; ring
    · rw [hj']; field_simp; push_cast; ring
    · rw [sA, sC]; simp only [sub_re, sub_im]; ring
  · refine gen (x := a - c) (y := b - c) (m := A) (n := B) K.ne' K'.ne' ?_ ?_ ?_
    · rw [hi']; field_simp; push_cast; ring
    · rw [hj']; field_simp; push_cast; ring
    · rw [sA, sB]; simp only [sub_re, sub_im]; ring

/-- Step 6: a point of the circle with the diameter `j j'` sees it under a right angle. -/
lemma thales {m j j' p : ℂ} (hm : m = (j + j') / 2) (h : dist p m = dist j m) :
    ((j' - p) * conj (j - p)).re = 0 := by
  have e1 := dist_sq p m
  have e2 := dist_sq j m
  rw [h, e2, hm] at e1
  simp at e1
  simp only [mul_re, sub_re, sub_im, conj_re, conj_im]
  linear_combination -e1

/-- `geo.shapes.arcs.proof`, for the three vertices. The midpoints of the arcs exist and are unique,
and (a), (b) and (c) hold. -/
theorem arcs (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) :
    ((∃! m, IsArcMid a b c m) ∧ (∃! m, IsArcMid b c a m) ∧ (∃! m, IsArcMid c a b m)) ∧
    ∀ ma mb mc j ja r ra, IsArcMid a b c ma → IsArcMid b c a mb → IsArcMid c a b mc →
      IsIncentre a b c j r → IsExcentre a b c ja ra →
      -- (a)
      ((Bisects a b c ma ∧ Bisects b c a mb ∧ Bisects c a b mc) ∧
        (Perpendicular a ma mb mc ∧ Perpendicular b mb mc ma ∧ Perpendicular c mc ma mb) ∧
        Triangle ma mb mc ∧ (∀ h, IsOrthocentre ma mb mc h ↔ h = j) ∧ j = ma + mb + mc) ∧
      -- (b)
      ((dist b ma = dist j ma ∧ dist c ma = dist j ma ∧ dist ja ma = dist j ma) ∧
        ma = (j + ja) / 2) ∧
      -- (c)
      ∃ u v w : ℂ, u ^ 2 = a ∧ v ^ 2 = b ∧ w ^ 2 = c ∧
        (ma = -(v * w) ∧ mb = -(w * u) ∧ mc = -(u * v)) ∧
        j = -(u * v + v * w + w * u) ∧ ja = u * v + w * u - v * w := by
  obtain ⟨ma, mb, mc, ⟨h1, h2, h3⟩, ⟨u, v, w, rfl, rfl, rfl, hma, hmb, hmc⟩, k1, k2, k3⟩ :=
    step12 ha hb hc hab hbc hca
  refine ⟨⟨⟨ma, h1, fun _ h => h.unique ha h1⟩, ⟨mb, h2, fun _ h => h.unique hb h2⟩,
    ⟨mc, h3, fun _ h => h.unique hc h3⟩⟩, ?_⟩
  intro ma' mb' mc' j ja r ra h1' h2' h3' hj hja
  obtain rfl := h1'.unique ha h1
  obtain rfl := h2'.unique hb h2
  obtain rfl := h3'.unique hc h3
  have T := unit_triangle ha hb hc hab hbc hca
  have root : ∀ {t : ℂ}, ‖t ^ 2‖ = 1 → ‖t‖ = 1 := fun h => by
    rw [norm_pow] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have nu := root ha
  have nv := root hb
  have nw := root hc
  have u0 := unit_ne nu
  have v0 := unit_ne nv
  have w0 := unit_ne nw
  have nma : ‖ma'‖ = 1 := by rw [hma, norm_neg, norm_mul, nv, nw, one_mul]
  have nmb : ‖mb'‖ = 1 := by rw [hmb, norm_neg, norm_mul, nw, nu, one_mul]
  have nmc : ‖mc'‖ = 1 := by rw [hmc, norm_neg, norm_mul, nu, nv, one_mul]
  -- no root is the negative of another, and no two are equal
  have p1 : u ≠ v ∧ u ≠ -v := ⟨fun h => hab (by rw [h]), fun h => hab (by rw [h, neg_sq])⟩
  have p2 : v ≠ w ∧ v ≠ -w := ⟨fun h => hbc (by rw [h]), fun h => hbc (by rw [h, neg_sq])⟩
  have p3 : w ≠ u ∧ w ≠ -u := ⟨fun h => hca (by rw [h]), fun h => hca (by rw [h, neg_sq])⟩
  have mab : ma' ≠ mb' := by
    rw [hma, hmb]; intro h
    exact p1.1.symm (mul_left_cancel₀ w0 (by linear_combination -h))
  have mbc : mb' ≠ mc' := by
    rw [hmb, hmc]; intro h
    exact p2.1.symm (mul_left_cancel₀ u0 (by linear_combination -h))
  have mca : mc' ≠ ma' := by
    rw [hmc, hma]; intro h
    exact p3.1.symm (mul_left_cancel₀ v0 (by linear_combination -h))
  have T' := unit_triangle nma nmb nmc mab mbc mca
  -- a vertex is not the midpoint of the opposite arc
  have ends : ∀ {a b c m : ℂ}, ‖a‖ = 1 → IsArcMid a b c m → a ≠ m := by
    rintro a b c m na ⟨β, γ, l1, l2, l3, l4, rfl⟩ rfl
    exact l4 _ ⟨by linarith, by linarith⟩ rfl
  -- Step 3
  have q1 : Perpendicular (u ^ 2) ma' mb' mc' :=
    (perpendicular_iff ha nma nmb nmc (ends ha h1) mbc).2 (by rw [hma, hmb, hmc]; ring)
  have q2 : Perpendicular (v ^ 2) mb' mc' ma' :=
    (perpendicular_iff hb nmb nmc nma (ends hb h2) mca).2 (by rw [hma, hmb, hmc]; ring)
  have q3 : Perpendicular (w ^ 2) mc' ma' mb' :=
    (perpendicular_iff hc nmc nma nmb (ends hc h3) mab).2 (by rw [hma, hmb, hmc]; ring)
  -- Step 4
  have O : IsOrthocentre ma' mb' mc' j := ⟨on_altitude (incentre_on_bisector T k1 hj) q1,
    on_altitude (incentre_on_bisector T.rot k2 hj.rot) q2,
    on_altitude (incentre_on_bisector T.rot.rot k3 hj.rot.rot) q3⟩
  have E := ortho_unit T' nma nmb nmc
  have js := (E j).1 O
  have jr : j = -(u * v + v * w + w * u) := by rw [js, hma, hmb, hmc]; ring
  -- Step 5
  have d1 : dist j ma' = ‖v + w‖ := by
    rw [dist_eq, jr, hma, show -(u * v + v * w + w * u) - -(v * w) = -u * (v + w) by ring, norm_mul,
      norm_neg, nu, one_mul]
  have d2 : dist (v ^ 2) ma' = ‖v + w‖ := by
    rw [dist_eq, hma, show v ^ 2 - -(v * w) = v * (v + w) by ring, norm_mul, nv, one_mul]
  have d3 : dist (w ^ 2) ma' = ‖v + w‖ := by
    rw [dist_eq, hma, show w ^ 2 - -(v * w) = w * (v + w) by ring, norm_mul, nw, one_mul]
  have mid : ma' = (j + (u * v + w * u - v * w)) / 2 := by rw [jr, hma]; ring
  -- Step 6
  have jj : ja = u * v + w * u - v * w := by
    obtain ⟨e1, e2⟩ := exterior T hj hja
    have t1 := thales mid (d2.trans d1.symm)
    have t2 := thales mid (d3.trans d1.symm)
    have hd : det (v ^ 2) (w ^ 2) j ≠ 0 := left_ne_zero_of_mul ((inside_iff T j).1 hj.1).1.ne'
    generalize u * v + w * u - v * w = j' at *
    -- the two exterior bisectors are not parallel
    simp only [mul_re, conj_re, conj_im, sub_re, sub_im] at e1 e2 t1 t2
    unfold det at hd
    simp only [sub_re, sub_im] at hd
    apply Complex.ext
    · apply mul_left_cancel₀ hd
      linear_combination (j.im - (w^2).im) * (e1 - t1) - (j.im - (v^2).im) * (e2 - t2)
    · apply mul_left_cancel₀ hd
      linear_combination -(j.re - (w^2).re) * (e1 - t1) + (j.re - (v^2).re) * (e2 - t2)
  refine ⟨⟨⟨k1, k2, k3⟩, ⟨q1, q2, q3⟩, T', fun h => by rw [E, js], js⟩,
    ⟨⟨d2.trans d1.symm, d3.trans d1.symm, ?_⟩, by rw [jj]; exact mid⟩,
    u, v, w, rfl, rfl, rfl, ⟨hma, hmb, hmc⟩, jr, jj⟩
  rw [jj, mid, dist_eq, dist_eq, ← norm_neg]; congr 1; ring

end Arche.Lessons.Next.N10Shapes.Circles

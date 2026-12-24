import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Points of the unit sphere of `ℝ³`, their distances, determinants, and angles seen from a point. -/

open InnerProductGeometry Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.GeoCauchy.Shared
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The determinant of three vectors. -/
def det (x y z : E) : ℝ := Matrix.det !![x 0, x 1, x 2; y 0, y 1, y 2; z 0, z 1, z 2]

lemma det_eq (x y z : E) : det x y z = x 0 * (y 1 * z 2 - y 2 * z 1)
    - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0) := by
  simp [det, Matrix.det_fin_three]; ring

lemma inner_eq (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma det_cycle (x y z : E) : det x y z = det y z x := by simp only [det_eq]; ring
lemma det_swap (x y z : E) : det x y z = -det y x z := by simp only [det_eq]; ring
lemma det_swap' (x y z : E) : det x y z = -det x z y := by simp only [det_eq]; ring
lemma det_neg (x y z : E) : det (-x) y z = -det x y z := by simp [det_eq]; ring

/-- The spherical distance `|xy|` of two points of the unit sphere: the angle between them. -/
def dist' (x y : E) : ℝ := angle x y

/-- The orthogonal projection to the plane orthogonal to the unit vector `x`. -/
def proj (x p : E) : E := p - ⟪x, p⟫ • x

/-- The angle at `x` between the great arcs from `x` to `p` and to `q`: the angle between the
projections of `p` and `q` to the tangent plane at `x`. -/
def ang (x p q : E) : ℝ := angle (proj x p) (proj x q)

lemma ang_comm (x p q : E) : ang x p q = ang x q p := angle_comm _ _

lemma unit_sq {x : E} (h : ‖x‖ = 1) : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
  rw [← inner_eq, real_inner_self_eq_norm_sq, h, one_pow]

lemma det_proj (x p q : E) : det x (proj x p) (proj x q) = det x p q := by
  simp only [det_eq, proj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma inner_proj {x : E} (h : ‖x‖ = 1) (p q : E) :
    ⟪proj x p, proj x q⟫ = ⟪p, q⟫ - ⟪x, p⟫ * ⟪x, q⟫ := by
  have e : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]
  simp only [proj, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, e,
    real_inner_comm x p]
  ring

lemma orth {x : E} (h : ‖x‖ = 1) (p : E) : ⟪x, proj x p⟫ = 0 := by
  have e : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h, one_pow]
  simp only [proj, inner_sub_right, real_inner_smul_right, e]; ring

/-- In the plane orthogonal to `x` the determinant and the inner product satisfy the relations of
sine and cosine. -/
lemma plane_sin {x a v w : E} (ha : ⟪x, a⟫ = 0) :
    det x a w * ⟪a, v⟫ - ⟪a, w⟫ * det x a v = ⟪a, a⟫ * det x v w := by
  have key : ⟪x, a⟫ * det a v w - ⟪a, a⟫ * det x v w + ⟪a, v⟫ * det x a w
      - ⟪a, w⟫ * det x a v = 0 := by simp only [inner_eq, det_eq]; ring
  rw [ha] at key; linarith

lemma plane_cos {x a v w : E} (h : ‖x‖ = 1) (ha : ⟪x, a⟫ = 0) (hv : ⟪x, v⟫ = 0)
    (hw : ⟪x, w⟫ = 0) :
    ⟪a, v⟫ * ⟪a, w⟫ + det x a v * det x a w = ⟪a, a⟫ * ⟪v, w⟫ := by
  have key : det x a v * det x a w = ⟪x, x⟫ * (⟪a, a⟫ * ⟪v, w⟫ - ⟪a, w⟫ * ⟪a, v⟫)
      - ⟪x, a⟫ * (⟪x, a⟫ * ⟪v, w⟫ - ⟪a, w⟫ * ⟪x, v⟫)
      + ⟪x, w⟫ * (⟪x, a⟫ * ⟪a, v⟫ - ⟪a, a⟫ * ⟪x, v⟫) := by
    simp only [inner_eq, det_eq]; ring
  rw [ha, hv, hw, real_inner_self_eq_norm_sq, h] at key; linarith

/-- If `v` lies to the left of `a`, the determinant is the product of the lengths and the sine. -/
lemma det_sin {x a v : E} (h : ‖x‖ = 1) (ha : ⟪x, a⟫ = 0) (hv : ⟪x, v⟫ = 0)
    (d : 0 ≤ det x a v) : det x a v = ‖a‖ * ‖v‖ * sin (angle a v) := by
  have p := plane_cos h ha hv hv
  have e := sin_angle_mul_norm_mul_norm a v
  have : ⟪a, a⟫ * ⟪v, v⟫ - ⟪a, v⟫ * ⟪a, v⟫ = det x a v ^ 2 := by linear_combination -p
  rw [this, sqrt_sq d] at e
  linarith

lemma cos_len (a v : E) : ⟪a, v⟫ = ‖a‖ * ‖v‖ * cos (angle a v) := by
  rw [← cos_angle_mul_norm_mul_norm a v]; ring

/-- Two vectors `v`, `w` to the left of `a`: the turn from `v` to `w` is the difference of the
turns from `a`. -/
lemma turn {x a v w : E} (h : ‖x‖ = 1) (a0 : a ≠ 0) (ha : ⟪x, a⟫ = 0) (hv : ⟪x, v⟫ = 0)
    (hw : ⟪x, w⟫ = 0) (dv : 0 ≤ det x a v) (dw : 0 ≤ det x a w) :
    det x v w = ‖v‖ * ‖w‖ * sin (angle a w - angle a v) ∧
    ⟪v, w⟫ = ‖v‖ * ‖w‖ * cos (angle a w - angle a v) := by
  have n0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr a0
  have s := plane_sin (v := v) (w := w) ha
  have c := plane_cos h ha hv hw
  rw [real_inner_self_eq_norm_sq, det_sin h ha hv dv, det_sin h ha hw dw, cos_len a v,
    cos_len a w] at s c
  have n2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 n0
  constructor
  · apply mul_left_cancel₀ n2
    rw [sin_sub, ← s]; ring
  · apply mul_left_cancel₀ n2
    rw [cos_sub, ← c]; ring

/-- Angles between vectors to the left of `a`. -/
lemma angle_turn {x a v w : E} (h : ‖x‖ = 1) (a0 : a ≠ 0) (ha : ⟪x, a⟫ = 0) (hv : ⟪x, v⟫ = 0)
    (hw : ⟪x, w⟫ = 0) (dv : 0 ≤ det x a v) (dw : 0 ≤ det x a w) (v0 : v ≠ 0) (w0 : w ≠ 0)
    (le : angle a v ≤ angle a w) : angle v w = angle a w - angle a v := by
  have e := (turn h a0 ha hv hw dv dw).2
  rw [cos_len v w] at e
  have c := mul_left_cancel₀ (mul_ne_zero (norm_ne_zero_iff.mpr v0) (norm_ne_zero_iff.mpr w0)) e
  exact injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨by linarith, by linarith [angle_le_pi a w, angle_nonneg a v]⟩ c

lemma angle_pos_of_det {x a v : E} (h : ‖x‖ = 1) (ha : ⟪x, a⟫ = 0) (hv : ⟪x, v⟫ = 0)
    (d : 0 < det x a v) : 0 < angle a v ∧ angle a v < π := by
  have e := det_sin h ha hv d.le
  have s : 0 < sin (angle a v) := by
    by_contra! n
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg a) (norm_nonneg v)) n
    linarith
  refine ⟨(angle_nonneg _ _).lt_of_ne ?_, (angle_le_pi _ _).lt_of_ne ?_⟩ <;> intro z
  · rw [← z, sin_zero] at s; exact lt_irrefl _ s
  · rw [z, sin_pi] at s; exact lt_irrefl _ s

lemma ne_zero_of_det {x a v : E} (d : det x a v ≠ 0) : a ≠ 0 ∧ v ≠ 0 := by
  constructor <;> rintro rfl <;> simp [det_eq] at d

lemma sin_pos_of_det {x a v w : E} (h : ‖x‖ = 1) (a0 : a ≠ 0) (ha : ⟪x, a⟫ = 0)
    (hv : ⟪x, v⟫ = 0) (hw : ⟪x, w⟫ = 0) (dv : 0 ≤ det x a v) (dw : 0 ≤ det x a w)
    (d : 0 < det x v w) : angle a v < angle a w := by
  have e := (turn h a0 ha hv hw dv dw).1
  by_contra! n
  have s : sin (angle a w - angle a v) ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [angle_le_pi a v, angle_nonneg a w])
  have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg v) (norm_nonneg w)) s
  linarith

/-- Turns add up: seen from `x` the points `p`, `q`, `r` follow each other to the left. -/
lemma ang_add {x p q r : E} (h : ‖x‖ = 1) (pq : 0 < det x p q) (pr : 0 < det x p r)
    (qr : 0 < det x q r) : ang x p r = ang x p q + ang x q r := by
  rw [← det_proj] at pq pr qr
  have lt := sin_pos_of_det h (ne_zero_of_det pq.ne').1 (orth h p) (orth h q) (orth h r) pq.le pr.le qr
  have := angle_turn h (ne_zero_of_det pq.ne').1 (orth h p) (orth h q) (orth h r) pq.le pr.le
    (ne_zero_of_det pq.ne').2 (ne_zero_of_det pr.ne').2 lt.le
  unfold ang; linarith

lemma ang_mem {x p q : E} (h : ‖x‖ = 1) (d : 0 < det x p q) : 0 < ang x p q ∧ ang x p q < π := by
  rw [← det_proj] at d
  exact angle_pos_of_det h (orth h p) (orth h q) d

/-! ### Lists of points

A list `p₁, …, pₙ` is a function on `ℕ` of which only the values at `0, …, n-1` count. -/

/-- A convex spherical polygon with `n` corners. -/
structure Convex (n : ℕ) (p : ℕ → E) : Prop where
  three : 3 ≤ n
  unit : ∀ i < n, ‖p i‖ = 1
  pos : ∀ i j k, i < j → j < k → k < n → 0 < det (p i) (p j) (p k)

/-- The next and the previous index modulo `n`. -/
def nxt (n i : ℕ) : ℕ := if i + 1 = n then 0 else i + 1
def prv (n i : ℕ) : ℕ := if i = 0 then n - 1 else i - 1

/-- The angle of the polygon at the corner `i`. -/
def corner (n : ℕ) (p : ℕ → E) (i : ℕ) : ℝ := ang (p i) (p (nxt n i)) (p (prv n i))

/-- The indices without `i`. -/
def skip (i j : ℕ) : ℕ := if j < i then j else j + 1

/-- Three corners in the cyclic order. -/
lemma Convex.cyc {n : ℕ} {p : ℕ → E} (c : Convex n p) {i j k : ℕ} (hi : i < n) (hj : j < n)
    (hk : k < n) (o : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)) :
    0 < det (p i) (p j) (p k) := by
  rcases o with o | o | o
  · exact c.pos _ _ _ o.1 o.2 hk
  · rw [det_cycle]; exact c.pos _ _ _ o.1 o.2 hi
  · rw [det_cycle, det_cycle]; exact c.pos _ _ _ o.1 o.2 hj
end
end Arche.Lessons.GeoCauchy.Shared

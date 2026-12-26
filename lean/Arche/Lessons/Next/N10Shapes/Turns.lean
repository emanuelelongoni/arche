import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.Complex.Angle
import Mathlib.Tactic

/-!
# Three turns that cancel

The plane is `ℂ`. Certificates for `geo.shapes.three-turns.proof`, `geo.shapes.on-the-sides.proof`
and `x.geo.shapes.treasure.solution`.
-/

namespace Arche.Lessons.Next.N10Shapes.Turns

open Complex EuclideanGeometry
open scoped ComplexConjugate Real

/-- The counterclockwise turn about `p` by the angle `t`. -/
noncomputable def turn (p : ℂ) (t : ℝ) (z : ℂ) : ℂ := p + exp (t * I) * (z - p)

/-- Twice the signed area of the triangle `p, q, r`. -/
def cross (p q r : ℂ) : ℝ := (q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)

/-- `p, q, r` are in counterclockwise order the corners of a triangle with the angles `α`, `β`, `γ`.
The angles are those of Mathlib, between `0` and `π`. -/
def IsTri (p q r : ℂ) (α β γ : ℝ) : Prop :=
  0 < cross p q r ∧ ∠ r p q = α ∧ ∠ p q r = β ∧ ∠ q r p = γ

/-- The reflection in the line through `a` and `b`, for `a ≠ b`. -/
noncomputable def refl (a b z : ℂ) : ℂ := a + (b - a) / conj (b - a) * conj (z - a)

/-! ### Turns -/

lemma turn_self (p : ℂ) (t : ℝ) : turn p t p = p := by simp [turn]

lemma turn_sub (p : ℂ) (t : ℝ) (z w : ℂ) : turn p t z - turn p t w = exp (t * I) * (z - w) := by
  simp only [turn]; ring

/-- Turns about one point add their angles. -/
lemma turn_turn (p : ℂ) (s t : ℝ) (z : ℂ) : turn p s (turn p t z) = turn p (s + t) z := by
  simp only [turn, ofReal_add, add_mul, exp_add]; ring

lemma turn_zero (p z : ℂ) : turn p 0 z = z := by simp [turn]

lemma turn_two_pi (p z : ℂ) : turn p (2 * π) z = z := by simp [turn, exp_two_pi_mul_I]

lemma exp_ne_one {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * π) : exp (t * I) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  have h2 : t = n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  have hπ := Real.pi_pos
  have a : (0 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith
  have b : (n : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  norm_cast at a b
  omega

/-- A turn that is not trivial fixes only its centre. -/
lemma eq_of_turn_eq {p z : ℂ} {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * π) (h : turn p t z = z) :
    z = p := by
  have h2 : (exp (t * I) - 1) * (z - p) = 0 := by
    simp only [turn] at h
    linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3) (exp_ne_one h0 h1)
  · exact sub_eq_zero.1 h3

/-- Three turns whose angles add up to a full turn make a shift. -/
lemma shift (p q r : ℂ) {a b c : ℝ} (h : a + b + c = 2 * π) (z w : ℂ) :
    turn p a (turn q b (turn r c z)) - turn p a (turn q b (turn r c w)) = z - w := by
  rw [turn_sub, turn_sub, turn_sub, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  have : (a * I + b * I + c * I : ℂ) = 2 * π * I := by
    have := congrArg (fun x : ℝ => (x : ℂ) * I) h
    push_cast at this
    linear_combination this
  rw [this, exp_two_pi_mul_I, one_mul]

/-- A shift with a fixed point is the identity. -/
lemma shift_id (p q r : ℂ) {a b c : ℝ} (h : a + b + c = 2 * π) {w : ℂ}
    (hw : turn p a (turn q b (turn r c w)) = w) (z : ℂ) :
    turn p a (turn q b (turn r c z)) = z := by
  have := shift p q r h z w
  rw [hw] at this
  linear_combination this

/-! ### Reflections -/

/-- What makes `refl a b` the reflection: it fixes the points of the line, and it changes the sign of
the part at a right angle to it. -/
lemma refl_spec {a b : ℂ} (h : a ≠ b) (x y : ℝ) :
    refl a b (a + (x + y * I) * (b - a)) = a + (x - y * I) * (b - a) := by
  have h1 : conj (b - a) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 h.symm)
  simp only [refl, add_sub_cancel_left, map_mul, map_add, conj_ofReal, conj_I]
  field_simp
  ring

lemma refl_comm {a b : ℂ} (h : a ≠ b) (z : ℂ) : refl a b z = refl b a z := by
  have h1 : conj b - conj a ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero _).2 (sub_ne_zero.2 h.symm)
  have h2 : conj a - conj b ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero _).2 (sub_ne_zero.2 h)
  simp only [refl, map_sub]
  field_simp
  ring

lemma refl_refl {a b : ℂ} (h : a ≠ b) (z : ℂ) : refl a b (refl a b z) = z := by
  have h1 : conj (b - a) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 h.symm)
  have h2 : b - a ≠ 0 := sub_ne_zero.2 h.symm
  simp only [refl, add_sub_cancel_left, map_mul, map_div₀, conj_conj]
  field_simp
  ring

/-- If the line `ac` arises from `ab` by the turn by `θ` about `a`, the two reflections make the turn
by `2θ`. -/
lemma refl_refl_eq_turn {a b c : ℂ} {s θ : ℝ} (hb : a ≠ b) (hs : 0 < s)
    (h : c - a = s * exp (θ * I) * (b - a)) (z : ℂ) :
    refl a c (refl a b z) = turn a (2 * θ) z := by
  have h1 : conj (b - a) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 hb.symm)
  have h2 : b - a ≠ 0 := sub_ne_zero.2 hb.symm
  have h3 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h4 : conj (exp (θ * I)) = (exp (θ * I))⁻¹ := by
    rw [← exp_conj, ← exp_neg]; simp
  have h5 : exp ((2 * θ : ℝ) * I) = exp (θ * I) * exp (θ * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have h6 := exp_ne_zero (θ * I)
  simp only [refl, turn, add_sub_cancel_left, h, h5, map_mul, map_div₀, conj_conj, h4, conj_ofReal]
  field_simp

/-! ### Triangles -/

lemma cross_rot (p q r : ℂ) : cross q r p = cross p q r := by simp only [cross]; ring

lemma cross_ne {p q r : ℂ} (h : 0 < cross p q r) : p ≠ q ∧ q ≠ r ∧ r ≠ p := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [cross] at h
  nlinarith

lemma IsTri.rot {p q r : ℂ} {α β γ : ℝ} (h : IsTri p q r α β γ) : IsTri q r p β γ α :=
  ⟨by rw [cross_rot]; exact h.1, h.2.2.1, h.2.2.2, h.2.1⟩

lemma cross_eq_im (p q r : ℂ) : cross p q r = ((r - p) * conj (q - p)).im := by
  simp [cross]; ring

lemma angle_div {p q r : ℂ} (hq : q ≠ p) (hr : r ≠ p) : ∠ r p q = |arg ((r - p) / (q - p))| := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    Complex.angle_eq_abs_arg (sub_ne_zero.2 hr) (sub_ne_zero.2 hq)]

/-- In counterclockwise order the side `pr` arises from the side `pq` by the turn by the angle at
`p`, up to its length. -/
lemma side {p q r : ℂ} (h : 0 < cross p q r) :
    ∃ s : ℝ, 0 < s ∧ r - p = s * exp ((∠ r p q : ℝ) * I) * (q - p) := by
  obtain ⟨h1, -, h3⟩ := cross_ne h
  have hq : q - p ≠ 0 := sub_ne_zero.2 h1.symm
  have hr : r - p ≠ 0 := sub_ne_zero.2 h3
  have him : 0 < ((r - p) / (q - p)).im := by
    rw [cross_eq_im] at h
    rw [div_eq_mul_inv, inv_def, ← mul_assoc, im_mul_ofReal]
    exact mul_pos h (inv_pos.2 (normSq_pos.2 hq))
  refine ⟨‖(r - p) / (q - p)‖, norm_pos_iff.2 (div_ne_zero hr hq), ?_⟩
  rw [angle_div h1.symm h3, abs_of_nonneg (arg_nonneg_iff.2 him.le), norm_mul_exp_arg_mul_I,
    div_mul_cancel₀ _ hq]

lemma cross_of_side {p q r : ℂ} {s α : ℝ} (hq : q ≠ p) (hs : 0 < s) (h0 : 0 < α) (h1 : α < π)
    (h : r - p = s * exp (α * I) * (q - p)) : 0 < cross p q r := by
  rw [cross_eq_im, h, mul_assoc, mul_conj, im_mul_ofReal, im_ofReal_mul, exp_ofReal_mul_I_im]
  exact mul_pos (mul_pos hs (Real.sin_pos_of_pos_of_lt_pi h0 h1))
    (normSq_pos.2 (sub_ne_zero.2 hq))

lemma angle_of_side {p q r : ℂ} {s α : ℝ} (hq : q ≠ p) (hs : 0 < s) (h0 : 0 < α) (h1 : α < π)
    (h : r - p = s * exp (α * I) * (q - p)) : ∠ r p q = α := by
  have hq' : q - p ≠ 0 := sub_ne_zero.2 hq
  have hr : r ≠ p := by
    rw [← sub_ne_zero, h]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hs.ne') (exp_ne_zero _)) hq'
  rw [angle_div hq hr, h, mul_div_cancel_right₀ _ hq', arg_ofReal_mul hs, exp_mul_I,
    arg_cos_add_sin_mul_I ⟨by linarith, h1.le⟩, abs_of_pos h0]

/-! ### Three turns -/

/-- Step 1. The turns about the corners cancel: six reflections, two and two the same. -/
theorem turns_of_tri {p q r : ℂ} {α β γ : ℝ} (h : IsTri p q r α β γ) (z : ℂ) :
    turn p (2 * α) (turn q (2 * β) (turn r (2 * γ) z)) = z := by
  have key : ∀ {p q r : ℂ} {α β γ : ℝ}, IsTri p q r α β γ → ∀ z,
      turn p (2 * α) z = refl r p (refl p q z) := by
    intro p q r α β γ h z
    obtain ⟨h1, -, h3⟩ := cross_ne h.1
    obtain ⟨s, hs, e⟩ := side h.1
    rw [h.2.1] at e
    rw [refl_comm h3, refl_refl_eq_turn h1 hs e]
  obtain ⟨h1, h2, h3⟩ := cross_ne h.1
  rw [key h, key h.rot, key h.rot.rot, refl_refl h1, refl_refl h2, refl_refl h3]

/-- For `α + β < π` there is a triangle with these angles on the side `pq`, on its left. -/
lemma exists_tri {p q : ℂ} (hpq : p ≠ q) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ = π) : ∃ r, IsTri p q r α β γ := by
  have sα := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have sβ := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have sγ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have e1 : Real.sin γ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
    rw [← Real.sin_add, ← Real.sin_pi_sub]; congr 1; linarith
  set r : ℂ := p + (Real.sin β / Real.sin γ : ℝ) * exp (α * I) * (q - p) with hr
  have h1 : r - p = (Real.sin β / Real.sin γ : ℝ) * exp (α * I) * (q - p) := by rw [hr]; ring
  have hc := cross_of_side hpq.symm (div_pos sβ sγ) hα (by linarith) h1
  have hrq : r ≠ q := (cross_ne hc).2.1.symm
  have h2 : p - q = (Real.sin γ / Real.sin α : ℝ) * exp (β * I) * (r - q) := by
    have h3 : r - q = ((Real.sin β / Real.sin γ : ℝ) * exp (α * I) - 1) * (q - p) := by
      rw [hr]; ring
    have h4 : (Real.sin γ / Real.sin α : ℝ) * exp (β * I) *
        ((Real.sin β / Real.sin γ : ℝ) * exp (α * I) - 1) = -1 := by
      have a : (Real.sin α : ℂ) ≠ 0 := by exact_mod_cast sα.ne'
      have g : (Real.sin γ : ℂ) ≠ 0 := by exact_mod_cast sγ.ne'
      have e2 : (Real.sin γ : ℂ) = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
        exact_mod_cast e1
      have e3 : (Real.sin β : ℂ) ^ 2 + (Real.cos β : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq β
      simp only [exp_mul_I, ← ofReal_cos, ← ofReal_sin, ofReal_div]
      field_simp
      rw [e2]
      linear_combination (Real.sin α : ℂ) * (Real.sin β : ℂ) ^ 2 * I_sq - (Real.sin α : ℂ) * e3
    rw [h3, ← mul_assoc, h4]; ring
  have a1 := angle_of_side hpq.symm (div_pos sβ sγ) hα (by linarith) h1
  have a2 := angle_of_side hrq (div_pos sγ sα) hβ (by linarith) h2
  refine ⟨r, hc, a1, a2, ?_⟩
  have := EuclideanGeometry.angle_add_angle_add_angle_eq_pi r hpq.symm
  rw [a1, a2] at this
  linarith

/-- **Certifies `geo.shapes.three-turns.proof`.** -/
theorem three_turns {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = π)
    (p q r : ℂ) :
    turn p (2 * α) ∘ turn q (2 * β) ∘ turn r (2 * γ) = id ↔
      (p = q ∧ q = r) ∨ IsTri p q r α β γ := by
  constructor
  · intro h
    have h' : ∀ z, turn p (2 * α) (turn q (2 * β) (turn r (2 * γ) z)) = z := congrFun h
    by_cases hpq : p = q
    · -- Step 2: the product of the first two turns is a turn about `p`, and it fixes `r`
      left
      subst hpq
      refine ⟨rfl, ?_⟩
      have h1 := h' r
      rw [turn_self, turn_turn] at h1
      exact (eq_of_turn_eq (by linarith) (by linarith) h1).symm
    · -- Step 3
      right
      obtain ⟨r', hr'⟩ := exists_tri hpq hα hβ hγ hs
      have inj : ∀ {z w : ℂ}, turn p (2 * α) (turn q (2 * β) z) =
          turn p (2 * α) (turn q (2 * β) w) → z = w := by
        intro z w e
        have e1 := sub_eq_zero.2 e
        rw [turn_sub, turn_sub] at e1
        simpa [exp_ne_zero, sub_eq_zero] using e1
      -- the two turns are equal, and so are their only fixed points
      have h2 : ∀ z, turn r' (2 * γ) z = turn r (2 * γ) z := fun z =>
        inj ((turns_of_tri hr' z).trans (h' z).symm)
      have h3 : r = r' := eq_of_turn_eq (by linarith) (by linarith) ((h2 r).trans (turn_self _ _))
      rwa [h3]
  · rintro (⟨rfl, rfl⟩ | h)
    · -- Step 2: the angles add up to a full turn
      funext z
      simp only [Function.comp, turn_turn, id]
      rw [show 2 * α + (2 * β + 2 * γ) = 2 * π by linarith, turn_two_pi]
    · funext z
      exact turns_of_tri h z

/-! ### Isosceles triangles on the sides -/

/-- Three points on a circle that come one from the other by counterclockwise turns `2α`, `2γ`, `2β`
with the sum `2π` are in counterclockwise order. -/
lemma cross_circle (P C : ℂ) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (h : α + γ < π) :
    0 ≤ cross C (turn P (2 * α) C) (turn P (2 * γ) (turn P (2 * α) C)) := by
  have e : cross C (turn P (2 * α) C) (turn P (2 * γ) (turn P (2 * α) C)) =
      normSq (C - P) * (4 * Real.sin α * Real.sin γ * Real.sin (α + γ)) := by
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 := Real.sin_sq_add_cos_sq γ
    have a1 : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith
    have a2 : Real.cos γ ^ 2 = 1 - Real.sin γ ^ 2 := by linarith
    have b : normSq (C - P) * (4 * Real.sin α * Real.sin γ * Real.sin (α + γ)) =
        normSq (C - P) * (Real.sin (2 * α) + Real.sin (2 * γ) - Real.sin (2 * γ + 2 * α)) := by
      congr 1
      rw [Real.sin_add, Real.sin_add, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul,
        Real.cos_two_mul]
      linear_combination (4 * Real.sin α * Real.cos α) * h2 + 4 * Real.sin γ * Real.cos γ * h1
    rw [b, turn_turn]
    simp only [cross, turn, normSq_apply, add_re, add_im, mul_re, mul_im, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im, sub_re, sub_im]
    have c1 : Real.sin (2 * γ + 2 * α) * Real.cos (2 * α) -
        Real.cos (2 * γ + 2 * α) * Real.sin (2 * α) = Real.sin (2 * γ) := by
      rw [← Real.sin_sub]; congr 1; ring
    linear_combination ((C.re - P.re) ^ 2 + (C.im - P.im) ^ 2) * c1
  rw [e]
  have := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have := Real.sin_pos_of_pos_of_lt_pi (add_pos hα hγ) h
  have := normSq_nonneg (C - P)
  positivity

/-- **Certifies `geo.shapes.on-the-sides.proof`.** -/
theorem on_the_sides {A B C : ℂ} (hABC : 0 < cross A B C) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hs : α + β + γ = π) {P Q R : ℂ} (hP : turn P (2 * α) C = B)
    (hQ : turn Q (2 * β) A = C) (hR : turn R (2 * γ) B = A) : IsTri P Q R α β γ := by
  -- Step 1: the product in the order `Q, R, P` is a shift that fixes `C`
  have h1 : ∀ z, turn Q (2 * β) (turn R (2 * γ) (turn P (2 * α) z)) = z :=
    shift_id Q R P (by linarith) (w := C) (by rw [hP, hR, hQ])
  have h2 : turn P (2 * α) ∘ turn Q (2 * β) ∘ turn R (2 * γ) = id := by
    funext z
    have h3 : turn P (2 * α) (turn P (-(2 * α)) z) = z := by
      rw [turn_turn, add_neg_cancel, turn_zero]
    have h4 := h1 (turn P (-(2 * α)) z)
    rw [h3] at h4
    simp only [Function.comp, id]
    rw [h4, h3]
  rcases (three_turns hα hβ hγ hs P Q R).1 h2 with ⟨rfl, rfl⟩ | h
  · -- Step 2: the three points are not all equal
    exfalso
    have h5 := cross_circle P C hα hγ (by linarith)
    rw [hP, hR] at h5
    simp only [cross] at h5 hABC
    linarith
  · exact h

/-! ### The gallows are gone -/

/-- **Certifies `x.geo.shapes.treasure.solution`.** Oak `e`, pine `k`, gallows `g`, stakes `s` and `t`,
treasure `m`. A right turn multiplies the direction of the walk by `-i`, a left turn by `i`. -/
theorem treasure {e k : ℂ} (hek : e ≠ k) {s t m : ℂ → ℂ}
    (hs : ∀ g, s g = e + -I * (e - g)) (ht : ∀ g, t g = k + I * (k - g))
    (hm : ∀ g, m g = (s g + t g) / 2) :
    -- Step 1
    (∀ g, turn e (π / 2) g = s g ∧ turn k (π / 2) (t g) = g ∧ turn (m g) π (s g) = t g ∧
      turn (m g) π ∘ turn e (π / 2) ∘ turn k (π / 2) = id) ∧
    -- Step 2
    (∀ g, IsTri (m g) e k (π / 2) (π / 4) (π / 4)) ∧ (∀ g g', m g = m g') ∧
    -- Step 3 and the answer
    (∀ g, m g = (e + k) / 2 + I / 2 * (k - e)) ∧
    (∀ g, dist (m g) e = dist (m g) k ∧ ∠ e (m g) k = π / 2) ∧
    (∀ d : ℝ, 0 < d → e = 0 → k = d → ∀ g, m g = ⟨d / 2, d / 2⟩) := by
  have e2 : exp ((π / 2 : ℝ) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  have s1 : ∀ g, turn e (π / 2) g = s g := fun g => by
    rw [turn, e2, hs]; ring
  have s2 : ∀ g, turn k (π / 2) (t g) = g := fun g => by
    rw [turn, e2, ht]; linear_combination (k - g) * I_sq
  have s3 : ∀ g, turn (m g) π (s g) = t g := fun g => by
    rw [turn, exp_pi_mul_I, hm]; ring
  have s4 : ∀ g, turn (m g) π ∘ turn e (π / 2) ∘ turn k (π / 2) = id := fun g => by
    funext z
    exact shift_id (m g) e k (by ring) (w := t g) (by rw [s2, s1, s3]) z
  have hπ := Real.pi_pos
  have T : ∀ g, IsTri (m g) e k (π / 2) (π / 4) (π / 4) := fun g => by
    have h := (three_turns (α := π / 2) (β := π / 4) (γ := π / 4) (by linarith) (by linarith)
      (by linarith) (by linarith) (m g) e k).1 (by
        rw [show 2 * (π / 2) = π by ring, show 2 * (π / 4) = π / 2 by ring]; exact s4 g)
    exact h.resolve_left fun h => hek h.2
  have F : ∀ g, m g = (e + k) / 2 + I / 2 * (k - e) := fun g => by
    rw [hm, hs, ht]; ring
  refine ⟨fun g => ⟨s1 g, s2 g, s3 g, s4 g⟩, T, ?_, F, ?_, ?_⟩
  · -- the half turns about `m g` and `m g'` are both the inverse of the other two turns
    intro g g'
    have h1 := (congrFun (s4 g') (turn k (-(π / 2)) (turn e (-(π / 2)) (m g))))
    have h2 := (congrFun (s4 g) (turn k (-(π / 2)) (turn e (-(π / 2)) (m g))))
    simp only [Function.comp, id, turn_turn, add_neg_cancel, turn_zero, turn_self] at h1 h2
    exact eq_of_turn_eq hπ (by linarith) (h1.trans h2.symm)
  · intro g
    refine ⟨?_, by rw [EuclideanGeometry.angle_comm]; exact (T g).2.1⟩
    rw [dist_eq, dist_eq, F]
    have : (e + k) / 2 + I / 2 * (k - e) - e =
        -I * ((e + k) / 2 + I / 2 * (k - e) - k) := by
      linear_combination (k - e) / 2 * I_sq
    rw [this, norm_mul]; simp
  · rintro d - rfl hk g
    rw [F, hk]
    apply Complex.ext
    · simp
    · simp; ring

end Arche.Lessons.Next.N10Shapes.Turns

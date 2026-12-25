import Arche.Lessons.First.G1Motions.RightAngle
import Arche.Lessons.PlaneGeometry.Ptolemy

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.geo.motions.right-angle.squared-paper`, stated in the section
"Four points". The plane is the plane `ℂ` of the complex numbers, with its real inner product. The
circle over the segment from `a` to `c` is the circle around the midpoint of `a` and `c` through `a`.
-/

namespace Arche.Developments.SquaredPaper.Claim4

open Complex
open scoped ComplexConjugate RealInnerProductSpace
open Arche.Lessons.PlaneGeometry

/-- `a, b, c, d` are the corners of a rectangle, in this order: opposite sides are equal as vectors,
the angle at `a` is right, and the two sides at `a` are not 0. -/
def IsRectangle (a b c d : ℂ) : Prop :=
  a ≠ b ∧ a ≠ d ∧ c - b = d - a ∧ ⟪b - a, d - a⟫ = 0

/-- The point of the circle around `m` with the radius `r` at the angle `t`. -/
noncomputable def circlePoint (m : ℂ) (r t : ℝ) : ℂ := m + r * exp (t * I)

/-- `a, b, c, d` lie on a circle in this order: going round once, in one of the two directions, one
meets first `a`, then `b`, then `c`, then `d`. -/
def InOrderOnCircle (a b c d : ℂ) : Prop :=
  ∃ (m : ℂ) (r t₁ t₂ t₃ t₄ : ℝ), 0 < r ∧
    ((t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧ t₄ < t₁ + 2 * Real.pi) ∨
      (t₄ < t₃ ∧ t₃ < t₂ ∧ t₂ < t₁ ∧ t₁ < t₄ + 2 * Real.pi)) ∧
    a = circlePoint m r t₁ ∧ b = circlePoint m r t₂ ∧ c = circlePoint m r t₃ ∧
    d = circlePoint m r t₄

/-- The midpoint is the average. -/
theorem midpoint_eq (a b : ℂ) : midpoint ℝ a b = (a + b) / 2 := by
  rw [midpoint_eq_smul_add, real_smul, invOf_eq_inv]; push_cast; ring

/-- The order on a circle is one of the two orders of the certificate of Ptolemy's theorem. -/
theorem InOrderOnCircle.ordered {a b c d : ℂ} (h : InOrderOnCircle a b c d) :
    Ptolemy.ordered a b c d ∨ Ptolemy.ordered (conj a) (conj b) (conj c) (conj d) := by
  obtain ⟨m, r, t₁, t₂, t₃, t₄, hr, h | h, rfl, rfl, rfl, rfl⟩ := h
  · exact .inl ⟨m, r, t₁, t₂, t₃, t₄, ofReal_ne_zero.2 hr.ne', h.1, h.2.1, h.2.2.1, h.2.2.2,
      rfl, rfl, rfl, rfl⟩
  · have key : ∀ t : ℝ, conj (circlePoint m r t) = conj m + r * Ptolemy.unit (-t) := fun t => by
      simp [circlePoint, Ptolemy.unit, ← exp_conj]
    exact .inr ⟨conj m, r, -t₁, -t₂, -t₃, -t₄, ofReal_ne_zero.2 hr.ne', by linarith, by linarith,
      by linarith, by linarith, key _, key _, key _, key _⟩

/-- Ptolemy's inequality, from the identity and the triangle inequality. -/
theorem ptolemy_le (a b c d : ℂ)
    (h : (a - c) * (b - d) = (a - b) * (c - d) + (b - c) * (a - d)) :
    ‖a - c‖ * ‖b - d‖ ≤ ‖a - b‖ * ‖c - d‖ + ‖b - c‖ * ‖a - d‖ := by
  rw [← norm_mul, h, ← norm_mul, ← norm_mul]
  exact norm_add_le _ _

theorem ptolemy_eq {a b c d : ℂ} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (cd : c ≠ d) (h : InOrderOnCircle a b c d) :
    ‖a - c‖ * ‖b - d‖ = ‖a - b‖ * ‖c - d‖ + ‖b - c‖ * ‖a - d‖ :=
  (Ptolemy.identity a b c d ab ac ad bc bd cd).2 h.ordered

namespace IsRectangle
variable {a b c d : ℂ}

/-- The next corner may be taken as the first one. -/
theorem rotate (h : IsRectangle a b c d) : IsRectangle b c d a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun e => h2 ?_, h1.symm, by linear_combination -h3, ?_⟩
  · rw [e, sub_self] at h3
    exact (sub_eq_zero.1 h3.symm).symm
  · rw [h3, real_inner_comm, ← neg_sub b a, inner_neg_left, h4, neg_zero]

/-- Each corner sees the diagonal through its two neighbours at a right angle. -/
theorem angle (h : IsRectangle a b c d) : ⟪a - b, c - b⟫ = 0 := by
  rw [real_inner_comm]; exact h.rotate.2.2.2

theorem diagonal_ne (h : IsRectangle a b c d) : a ≠ c := fun e => by
  have h1 := h.angle
  rw [← e, inner_self_eq_zero] at h1
  exact h.1 (sub_eq_zero.1 h1)

/-- The two other corners lie on the circle over a diagonal, by the theorem on the right angle over a
segment. -/
theorem on_circle (h : IsRectangle a b c d) :
    dist b (midpoint ℝ a c) = dist a (midpoint ℝ a c) ∧
      dist d (midpoint ℝ a c) = dist a (midpoint ℝ a c) := by
  refine ⟨(Arche.Lessons.First.G1Motions.RightAngle.part_a a c b).1 h.angle,
    (Arche.Lessons.First.G1Motions.RightAngle.part_a a c d).1 ?_⟩
  rw [real_inner_comm]
  exact h.rotate.rotate.angle

/-- The corners of a rectangle lie on a circle in the order in which they are named. -/
theorem inOrder (h : IsRectangle a b c d) : InOrderOnCircle a b c d := by
  obtain ⟨m, hm⟩ : ∃ m, m = midpoint ℝ a c := ⟨_, rfl⟩
  have hm2 : m = (a + c) / 2 := by
    rw [hm, midpoint_eq]
  have hc : c = m - (a - m) := by rw [hm2]; ring
  have hd : d = m - (b - m) := by rw [hm2]; linear_combination -h.2.2.1
  have hn : ‖b - m‖ = ‖a - m‖ := by
    have := h.on_circle.1
    rwa [← hm, dist_eq_norm, dist_eq_norm] at this
  have hu : a - m ≠ 0 := fun e => h.diagonal_ne (by
    rw [e, sub_zero] at hc; rw [hc]; exact sub_eq_zero.1 e)
  have hr : 0 < ‖a - m‖ := norm_pos_iff.2 hu
  obtain ⟨z, hz⟩ : ∃ z, z = (b - m) / (a - m) := ⟨_, rfl⟩
  have hz1 : ‖z‖ = 1 := by rw [hz, norm_div, hn, div_self hr.ne']
  have hbz : b - m = (a - m) * z := by rw [hz]; field_simp
  have ez : exp (arg z * I) = z := by
    have := norm_mul_exp_arg_mul_I z
    rwa [hz1, ofReal_one, one_mul] at this
  have eu := norm_mul_exp_arg_mul_I (a - m)
  have h0 : arg z ≠ 0 := fun e => h.1 (by
    rw [e, ofReal_zero, zero_mul, exp_zero] at ez
    rw [← ez, mul_one] at hbz; exact (sub_left_inj.1 hbz).symm)
  have hpi : arg z ≠ Real.pi := fun e => h.rotate.1 (by
    rw [e, exp_pi_mul_I] at ez
    rw [← ez] at hbz; rw [hc]; linear_combination hbz)
  have hlt := lt_of_le_of_ne (arg_le_pi z) hpi
  have hgt := neg_pi_lt_arg z
  -- the four corners at the angles `s`, `s + arg z`, `s ± π`, `s + arg z ± π`
  have ea : a = circlePoint m ‖a - m‖ (arg (a - m)) := by
    unfold circlePoint; rw [eu]; ring
  have eb : b = circlePoint m ‖a - m‖ (arg (a - m) + arg z) := by
    unfold circlePoint
    rw [ofReal_add, add_mul, exp_add, ez, ← mul_assoc, eu]; linear_combination hbz
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · refine ⟨m, ‖a - m‖, arg (a - m), arg (a - m) + arg z, arg (a - m) - Real.pi,
      arg (a - m) + arg z - Real.pi, hr, .inr ⟨by linarith, by linarith, by linarith,
      by linarith⟩, ea, eb, ?_, ?_⟩
    · unfold circlePoint
      rw [ofReal_sub, sub_mul, exp_sub_pi_mul_I, mul_neg, eu]; linear_combination hc
    · unfold circlePoint
      rw [ofReal_sub, sub_mul, exp_sub_pi_mul_I, ofReal_add, add_mul, exp_add, ez, mul_neg,
        ← mul_assoc, eu]
      linear_combination hd - hbz
  · refine ⟨m, ‖a - m‖, arg (a - m), arg (a - m) + arg z, arg (a - m) + Real.pi,
      arg (a - m) + arg z + Real.pi, hr, .inl ⟨by linarith, by linarith, by linarith,
      by linarith⟩, ea, eb, ?_, ?_⟩
    · unfold circlePoint
      rw [ofReal_add, add_mul, exp_add_pi_mul_I, mul_neg, eu]; linear_combination hc
    · unfold circlePoint
      rw [ofReal_add, add_mul, exp_add_pi_mul_I, ofReal_add, add_mul, exp_add, ez, mul_neg,
        ← mul_assoc, eu]
      linear_combination hd - hbz

end IsRectangle

/-- The differences of consecutive midpoints of a quadrilateral. -/
theorem midpoints (a b c d : ℂ) :
    midpoint ℝ b c - midpoint ℝ a b = (c - a) / 2 ∧
      midpoint ℝ c d - midpoint ℝ d a = (c - a) / 2 := by
  simp only [midpoint_eq]
  constructor <;> ring

/-- The claim `m4`. -/
theorem certificate :
    -- the four corners of a rectangle lie on the circle over a diagonal, since each of the two other
    -- corners sees the diagonal at a right angle; and they are different and lie there in order
    (∀ a b c d : ℂ, IsRectangle a b c d →
      (⟪a - b, c - b⟫ = 0 ∧ ⟪a - d, c - d⟫ = 0) ∧
      ({a, b, c, d} : Set ℂ) ⊆ Metric.sphere (midpoint ℝ a c) (dist a (midpoint ℝ a c)) ∧
      ({a, b, c, d} : Set ℂ) ⊆ Metric.sphere (midpoint ℝ b d) (dist b (midpoint ℝ b d)) ∧
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧ InOrderOnCircle a b c d) ∧
    -- the identity, and Ptolemy's inequality from it
    (∀ a b c d : ℂ, (a - c) * (b - d) = (a - b) * (c - d) + (b - c) * (a - d)) ∧
    (∀ a b c d : ℂ, ‖a - c‖ * ‖b - d‖ ≤ ‖a - b‖ * ‖c - d‖ + ‖b - c‖ * ‖a - d‖) ∧
    -- for four different points on a circle in this order, equality
    (∀ a b c d : ℂ, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → InOrderOnCircle a b c d →
      ‖a - c‖ * ‖b - d‖ = ‖a - b‖ * ‖c - d‖ + ‖b - c‖ * ‖a - d‖) ∧
    -- a rectangle with the sides `s`, `t` and the diagonal `e`: opposite sides are equal, both
    -- diagonals are `e`, and Ptolemy's equation reads `e e = s s + t t`
    (∀ (a b c d : ℂ) (s t e : ℝ), IsRectangle a b c d → ‖a - b‖ = s → ‖b - c‖ = t → ‖a - c‖ = e →
      ‖c - d‖ = s ∧ ‖a - d‖ = t ∧ ‖b - d‖ = e ∧ e ^ 2 = s ^ 2 + t ^ 2) ∧
    -- the midpoints of `ab`, `bc`, `cd`, `da` form a parallelogram
    (∀ a b c d : ℂ, midpoint ℝ b c - midpoint ℝ a b = (c - a) / 2 ∧
      midpoint ℝ c d - midpoint ℝ d a = (c - a) / 2) ∧
    -- and after an affine map `f` the images of the midpoints are the midpoints of the images and
    -- form a parallelogram again
    ∀ (f : ℂ →ᵃ[ℝ] ℂ) (a b c d : ℂ),
      (f (midpoint ℝ a b) = midpoint ℝ (f a) (f b) ∧ f (midpoint ℝ b c) = midpoint ℝ (f b) (f c) ∧
        f (midpoint ℝ c d) = midpoint ℝ (f c) (f d) ∧
        f (midpoint ℝ d a) = midpoint ℝ (f d) (f a)) ∧
      f (midpoint ℝ b c) - f (midpoint ℝ a b) = (f c - f a) / 2 ∧
      f (midpoint ℝ c d) - f (midpoint ℝ d a) = (f c - f a) / 2 := by
  have id4 : ∀ a b c d : ℂ, (a - c) * (b - d) = (a - b) * (c - d) + (b - c) * (a - d) :=
    fun a b c d => by ring
  have sph : ∀ a b c d : ℂ, IsRectangle a b c d →
      ({a, b, c, d} : Set ℂ) ⊆ Metric.sphere (midpoint ℝ a c) (dist a (midpoint ℝ a c)) := by
    rintro a b c d h x (rfl | rfl | rfl | rfl)
    · exact rfl
    · exact h.on_circle.1
    · rw [Metric.mem_sphere, dist_right_midpoint, dist_left_midpoint]
    · exact h.on_circle.2
  have ne : ∀ a b c d : ℂ, IsRectangle a b c d →
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := fun a b c d h =>
    ⟨h.1, h.diagonal_ne, h.2.1, h.rotate.1, h.rotate.diagonal_ne, h.rotate.rotate.1⟩
  refine ⟨fun a b c d h => ⟨⟨h.angle, ?_⟩, sph a b c d h, ?_, ne a b c d h, h.inOrder⟩, id4,
    fun a b c d => ptolemy_le a b c d (id4 a b c d),
    fun a b c d ab ac ad bc bd cd h => ptolemy_eq ab ac ad bc bd cd h, ?_, midpoints,
    fun f a b c d => ⟨⟨f.map_midpoint _ _, f.map_midpoint _ _, f.map_midpoint _ _,
      f.map_midpoint _ _⟩, ?_⟩⟩
  · rw [real_inner_comm]; exact h.rotate.rotate.angle
  · refine subset_trans ?_ (sph b c d a h.rotate)
    rintro x (rfl | rfl | rfl | rfl) <;> simp
  · rintro a b c d s t e h rfl rfl rfl
    have h1 : ‖c - d‖ = ‖a - b‖ := by
      rw [norm_sub_rev a b, show c - d = b - a by linear_combination h.2.2.1]
    have h2 : ‖a - d‖ = ‖b - c‖ := by rw [norm_sub_rev, norm_sub_rev b c, h.2.2.1]
    -- both diagonals are diameters of the circle
    have h3 : ‖b - d‖ = ‖a - c‖ := by
      have e1 := h.on_circle.1
      have e2 : midpoint ℝ a c = midpoint ℝ b d := by
        simp only [midpoint_eq_smul_add]
        rw [show a + c = b + d by linear_combination h.2.2.1]
      nth_rw 1 [e2] at e1
      rw [dist_left_midpoint, dist_left_midpoint, dist_eq_norm, dist_eq_norm] at e1
      exact mul_left_cancel₀ (by norm_num) e1
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := ne a b c d h
    have h4 := ptolemy_eq n1 n2 n3 n4 n5 n6 h.inOrder
    rw [h1, h2, h3] at h4
    exact ⟨h1, h2, h3, by linear_combination h4⟩
  · simp only [AffineMap.map_midpoint]
    exact midpoints (f a) (f b) (f c) (f d)

end Arche.Developments.SquaredPaper.Claim4

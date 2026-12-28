import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.ana.complex.cauchy-riemann.square-every-point`, stated in the
opening and in the question "Now look at -2i".

The first line is the set of the points `1 + iy`, the second the set of the points `x + i`, with real
`y` and `x`. Their squares are the two parabolas. An angle between two velocities is Mathlib's angle
between vectors of the real plane `ℂ`, a number from `0` to `π`.
-/

namespace Arche.Developments.SquareEveryPoint.Claim1

open Complex

/-- The curve `y ↦ (1 + iy)²`. -/
noncomputable def first (y : ℝ) : ℂ := (1 + y * I) ^ 2

/-- The curve `x ↦ (x + i)²`. -/
noncomputable def second (x : ℝ) : ℂ := (x + I) ^ 2

/-- The first curve in coordinates. -/
theorem first_eq (y : ℝ) : first y = ((1 - y ^ 2 : ℝ) : ℂ) + ((2 * y : ℝ) : ℂ) * I := by
  rw [first]
  push_cast
  linear_combination (y : ℂ) ^ 2 * I_sq

/-- The second curve in coordinates. -/
theorem second_eq (x : ℝ) : second x = ((x ^ 2 - 1 : ℝ) : ℂ) + ((2 * x : ℝ) : ℂ) * I := by
  rw [second]
  push_cast
  linear_combination I_sq

theorem first_re_im (y : ℝ) : (first y).re = 1 - y ^ 2 ∧ (first y).im = 2 * y := by
  rw [first_eq, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im]
  constructor <;> ring

theorem second_re_im (x : ℝ) : (second x).re = x ^ 2 - 1 ∧ (second x).im = 2 * x := by
  rw [second_eq, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im]
  constructor <;> ring

/-- The first curve reaches `2i` at `y = 1` only, and `-2i` at `y = -1` only. -/
theorem first_iff (y : ℝ) : (first y = 2 * I ↔ y = 1) ∧ (first y = -2 * I ↔ y = -1) := by
  constructor <;> rw [Complex.ext_iff, (first_re_im y).1, (first_re_im y).2] <;> constructor
  · rintro ⟨_, h⟩
    norm_num at h
    linarith
  · rintro rfl
    norm_num
  · rintro ⟨_, h⟩
    norm_num at h
    linarith
  · rintro rfl
    norm_num

/-- The second curve reaches `2i` at `x = 1` only, and `-2i` at `x = -1` only. -/
theorem second_iff (x : ℝ) : (second x = 2 * I ↔ x = 1) ∧ (second x = -2 * I ↔ x = -1) := by
  constructor <;> rw [Complex.ext_iff, (second_re_im x).1, (second_re_im x).2] <;> constructor
  · rintro ⟨_, h⟩
    norm_num at h
    linarith
  · rintro rfl
    norm_num
  · rintro ⟨_, h⟩
    norm_num at h
    linarith
  · rintro rfl
    norm_num

/-- A step upwards from `1 + iy` is multiplied by `2(1 + iy)`. -/
theorem first_velocity (y : ℝ) : HasDerivAt first (2 * (1 + y * I) * I) y := by
  have h : HasDerivAt (fun w : ℂ => (1 + w * I) ^ 2) (2 * (1 + y * I) * I) (y : ℂ) := by
    simpa using (((hasDerivAt_id (y : ℂ)).mul_const I).const_add 1).fun_pow 2
  exact h.comp_ofReal

/-- A step to the right from `x + i` is multiplied by `2(x + i)`. -/
theorem second_velocity (x : ℝ) : HasDerivAt second (2 * (x + I)) x := by
  have h : HasDerivAt (fun w : ℂ => (w + I) ^ 2) (2 * (x + I)) (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).add_const I).fun_pow 2
  exact h.comp_ofReal

/-- Two arrows of which the second is the first after a quarter turn make a right angle. -/
theorem angle_quarter (p : ℂ) : InnerProductGeometry.angle p (I * p) = Real.pi / 2 := by
  rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, Complex.inner]
  simp
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- exactly two common points, `2i` and `-2i`
    (Set.range first ∩ Set.range second = {2 * I, -2 * I} ∧ (2 * I : ℂ) ≠ -2 * I) ∧
    -- `-2i` is the square of `1 - i` only, on the first line, and of `-1 + i` only, on the second
    ((∀ y : ℝ, first y = -2 * I ↔ 1 + y * I = 1 - I) ∧
      ∀ x : ℝ, second x = -2 * I ↔ (x : ℂ) + I = -1 + I) ∧
    -- `2i` is on both lines the square of `1 + i` only
    ((∀ y : ℝ, first y = 2 * I ↔ 1 + y * I = 1 + I) ∧
      ∀ x : ℝ, second x = 2 * I ↔ (x : ℂ) + I = 1 + I) ∧
    -- the velocities at `-2i`; the second is the first after a quarter turn to the left
    (HasDerivAt first (2 + 2 * I) (-1) ∧ HasDerivAt second (-2 + 2 * I) (-1) ∧
      -2 + 2 * I = I * (2 + 2 * I)) ∧
    -- whenever the two curves meet, the velocities are not 0 and make a right angle
    ∀ x y : ℝ, first y = second x → ∀ p q : ℂ, HasDerivAt first p y → HasDerivAt second q x →
      p ≠ 0 ∧ q ≠ 0 ∧ InnerProductGeometry.angle p q = Real.pi / 2 := by
  have meet : ∀ x y : ℝ, first y = second x → (x = 1 ∧ y = 1) ∨ (x = -1 ∧ y = -1) := by
    intro x y h
    rw [Complex.ext_iff, (first_re_im y).1, (first_re_im y).2, (second_re_im x).1,
      (second_re_im x).2] at h
    obtain ⟨h₁, h₂⟩ := h
    obtain rfl : y = x := by linarith
    have : (y - 1) * (y + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have iff₁ : ∀ {a b : ℝ}, 1 + (a : ℂ) * I = 1 + b * I ↔ a = b := by
    intro a b
    rw [add_right_inj, mul_left_inj' I_ne_zero, ofReal_inj]
  have iff₂ : ∀ {a b : ℝ}, (a : ℂ) + I = b + I ↔ a = b := by
    intro a b
    rw [add_left_inj, ofReal_inj]
  refine ⟨⟨?_, ?_⟩, ⟨fun y => ?_, fun x => ?_⟩, ⟨fun y => ?_, fun x => ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, rfl⟩, x, h⟩
      rcases meet x y h.symm with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl ((first_iff y).1.2 h)
      · exact Or.inr ((first_iff y).2.2 h)
    · rintro (rfl | rfl)
      · exact ⟨⟨1, (first_iff 1).1.2 rfl⟩, 1, (second_iff 1).1.2 rfl⟩
      · exact ⟨⟨-1, (first_iff _).2.2 rfl⟩, -1, (second_iff _).2.2 rfl⟩
  · intro h
    have := congrArg im h
    norm_num at this
  · rw [(first_iff y).2, ← iff₁]
    push_cast
    ring_nf
  · rw [(second_iff x).2, ← iff₂]
    push_cast
    rfl
  · rw [(first_iff y).1, ← iff₁, ofReal_one, one_mul]
  · rw [(second_iff x).1, ← iff₂, ofReal_one]
  · convert first_velocity (-1) using 1
    push_cast
    linear_combination 2 * I_sq
  · convert second_velocity (-1) using 1
    push_cast
    ring
  · linear_combination -2 * I_sq
  · intro x y h p q hp hq
    rw [hp.unique (first_velocity y), hq.unique (second_velocity x)]
    have i₁ : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    have i₂ : (1 - I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    rcases meet x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e : 2 * (1 + ((1 : ℝ) : ℂ) * I) * I = I * (2 * (((1 : ℝ) : ℂ) + I)) := by
        push_cast
        ring
      have n : 2 * (((1 : ℝ) : ℂ) + I) ≠ 0 := by simpa using i₁
      rw [e]
      exact ⟨mul_ne_zero I_ne_zero n, n, by
        rw [InnerProductGeometry.angle_comm]; exact angle_quarter _⟩
    · have e : 2 * (((-1 : ℝ) : ℂ) + I) = I * (2 * (1 + ((-1 : ℝ) : ℂ) * I) * I) := by
        push_cast
        linear_combination (-2 + 2 * I) * I_sq
      have n : 2 * (1 + ((-1 : ℝ) : ℂ) * I) * I ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
        push_cast
        rwa [neg_one_mul, ← sub_eq_add_neg]
      rw [e]
      exact ⟨n, mul_ne_zero I_ne_zero n, angle_quarter _⟩

end Arche.Developments.SquareEveryPoint.Claim1

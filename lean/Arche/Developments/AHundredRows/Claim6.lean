import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AHundredRows.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.cancel.rectangular.a-hundred-rows`, from the problem
"An equation with an integral".

`C(I, ℝ)` is the set of the continuous functions from the interval `I` from `0` to `1` to the real
numbers.
-/

open MeasureTheory

/-- The interval from `0` to `1`. -/
abbrev I : Set ℝ := Set.Icc 0 1

/-- The number `∫₀¹ y f(y) dy`. (`projIcc` sends each number of the interval to itself. It is there
because the integral is written for functions on the whole line.) -/
noncomputable def B (f : C(I, ℝ)) : ℝ :=
  ∫ y in (0 : ℝ)..1, y * f (Set.projIcc 0 1 zero_le_one y)

/-- `B f` is the usual integral from `0` to `1` for every function `F` on the line that agrees with
`f` on the interval. -/
theorem B_eq (f : C(I, ℝ)) (F : ℝ → ℝ) (h : ∀ y : I, F y = f y) :
    B f = ∫ y in (0 : ℝ)..1, y * F y := by
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le zero_le_one] at hy
  change y * f (Set.projIcc 0 1 zero_le_one y) = y * F y
  rw [Set.projIcc_of_mem zero_le_one hy, ← h ⟨y, hy⟩]

/-- The function `x ↦ c x` on the interval. -/
def line (c : ℝ) : C(I, ℝ) := ⟨fun x => c * x, by fun_prop⟩

/-- `∫₀¹ y (c y) dy = c / 3`. -/
theorem B_line (c : ℝ) : B (line c) = c / 3 := by
  rw [B_eq (line c) (fun y => c * y) fun _ => rfl]
  have h : ∀ y : ℝ, y * (c * y) = c * y ^ 2 := fun y => by ring
  simp only [h, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem integrable (f : C(I, ℝ)) : IntervalIntegrable
    (fun y : ℝ => y * f (Set.projIcc 0 1 zero_le_one y)) volume 0 1 :=
  (continuous_id.mul (f.continuous.comp continuous_projIcc)).intervalIntegrable 0 1

/-- `B` respects sums. -/
theorem B_add (f g : C(I, ℝ)) : B (f + g) = B f + B g := by
  rw [B, B, B, ← intervalIntegral.integral_add (integrable f) (integrable g)]
  simp only [add_apply, mul_add]

/-- A solution of the equation with the factor `k x` is `g` plus a multiple of `x`. -/
theorem solution_iff (k : ℝ) (f g : C(I, ℝ)) :
    (∀ x : I, f x - k * x * B f = g x) ↔ f = g + line (k * B f) := by
  rw [ContinuousMap.ext_iff]
  refine forall_congr' fun x => ?_
  rw [sub_eq_iff_eq_add]
  exact Iff.of_eq (congrArg (f x = g x + ·) (mul_right_comm _ _ _))

/-- The claim `m6`. -/
theorem certificate :
    -- `B` is the integral of the equation
    (∀ (f : C(I, ℝ)) (F : ℝ → ℝ), (∀ y : I, F y = f y) → B f = ∫ y in (0 : ℝ)..1, y * F y) ∧
    -- exactly one solution, and the formula
    (∀ g f : C(I, ℝ), (∀ x : I, f x - x * B f = g x) ↔ ∀ x : I, f x = g x + 3 / 2 * x * B g) ∧
    (∀ g : C(I, ℝ), ∃! f : C(I, ℝ), ∀ x : I, f x - x * B f = g x) ∧
    -- with `3x`: when there is a solution, all of them, and that there are infinitely many
    (∀ g : C(I, ℝ), (∃ f : C(I, ℝ), ∀ x : I, f x - 3 * x * B f = g x) ↔ B g = 0) ∧
    (∀ g : C(I, ℝ), B g = 0 → (∀ x : I, g x - 3 * x * B g = g x) ∧
      (∀ f : C(I, ℝ), (∀ x : I, f x - 3 * x * B f = g x) ↔ ∃ c : ℝ, ∀ x : I, f x = g x + c * x) ∧
      {f : C(I, ℝ) | ∀ x : I, f x - 3 * x * B f = g x}.Infinite) := by
  -- the equation with the factor `x`
  have one : ∀ g f : C(I, ℝ), (∀ x : I, f x - x * B f = g x) ↔ f = g + line (3 / 2 * B g) := by
    intro g f
    have h := solution_iff 1 f g
    simp only [one_mul] at h
    rw [h]
    constructor <;> intro hf
    · have hb := congrArg B hf
      rw [B_add, B_line] at hb
      rw [show 3 / 2 * B g = B f by linarith]
      exact hf
    · have hb := congrArg B hf
      rw [B_add, B_line] at hb
      rw [show B f = 3 / 2 * B g by linarith]
      exact hf
  -- the equation with the factor `3x`
  have three : ∀ g : C(I, ℝ), B g = 0 → ∀ f : C(I, ℝ),
      (∀ x : I, f x - 3 * x * B f = g x) ↔ ∃ c : ℝ, f = g + line c := by
    intro g hg f
    rw [solution_iff]
    refine ⟨fun hf => ⟨_, hf⟩, fun ⟨c, hf⟩ => ?_⟩
    have hb := congrArg B hf
    rw [B_add, B_line, hg] at hb
    rw [show 3 * B f = c by linarith]
    exact hf
  refine ⟨B_eq, fun g f => ?_, fun g => ⟨_, (one g _).2 rfl, fun f hf => (one g f).1 hf⟩,
    fun g => ⟨fun ⟨f, hf⟩ => ?_, fun hg => ⟨g, fun x => by rw [hg, mul_zero, sub_zero]⟩⟩,
    fun g hg => ⟨fun x => by rw [hg, mul_zero, sub_zero], fun f => ?_, ?_⟩⟩
  · rw [one, ContinuousMap.ext_iff]
    exact forall_congr' fun x =>
      Iff.of_eq (congrArg (f x = g x + ·) (mul_right_comm _ _ _))
  · have hb := congrArg B ((solution_iff 3 f g).1 hf)
    rw [B_add, B_line] at hb
    linarith
  · rw [three g hg]
    exact exists_congr fun c => ContinuousMap.ext_iff
  · refine Set.infinite_of_injective_forall_mem (f := fun c : ℝ => g + line c) ?_
      fun c => (three g hg _).2 ⟨c, rfl⟩
    intro c d h
    have h1 := congrArg B h
    simp only [B_add, B_line] at h1
    linarith

end Arche.Developments.AHundredRows.Claim6

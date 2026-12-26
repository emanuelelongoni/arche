import Arche.Lessons.Next.N4Sheets.Roots

set_option autoImplicit false

/-! `x.top.sheets.circle-equation`: the equation `p² + q² = 1` for continuous functions. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.CircleEquation
open Arche.Lessons.Loops Lifting Roots
open scoped unitInterval

section
variable {Y : Type*} [TopologicalSpace Y] (p q : C(Y, ℂ))

/-- The function `h = p + iq`. -/
def sum : C(Y, ℂ) := ⟨fun y => p y + Complex.I * q y, by fun_prop⟩

/-- There is a continuous `g` with `p = cos g` and `q = sin g`. -/
def Solvable := ∃ g : C(Y, ℂ), ∀ y,
  p y = (Complex.exp (Complex.I * g y) + Complex.exp (-(Complex.I * g y))) / 2 ∧
  q y = (Complex.exp (Complex.I * g y) - Complex.exp (-(Complex.I * g y))) / (2 * Complex.I)

variable {p q} (h : ∀ y, p y ^ 2 + q y ^ 2 = 1)
include h

lemma product (y : Y) : (p y + Complex.I * q y) * (p y - Complex.I * q y) = 1 := by
  linear_combination h y - q y ^ 2 * Complex.I_sq

lemma sum_ne (y : Y) : sum p q y ≠ 0 := left_ne_zero_of_mul_eq_one (product h y)

/-- Step 1. -/
theorem step1 : Solvable p q ↔ ∃ l : C(Y, ℂ), ∀ y, Complex.exp (l y) = sum p q y := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨⟨fun y => Complex.I * g y, by fun_prop⟩, fun y => ?_⟩
    change _ = p y + Complex.I * q y
    rw [(hg y).1, (hg y).2]
    have := Complex.I_ne_zero
    field_simp
    ring_nf
    rfl
  · rintro ⟨l, hl⟩
    refine ⟨⟨fun y => -Complex.I * l y, by fun_prop⟩, fun y => ?_⟩
    have e : Complex.I * (-Complex.I * l y) = l y := by linear_combination -l y * Complex.I_sq
    have h1 : Complex.exp (l y) = p y + Complex.I * q y := hl y
    -- `p - iq = 1/h`
    have h2 : Complex.exp (-l y) = p y - Complex.I * q y := by
      rw [Complex.exp_neg, h1]
      exact inv_eq_of_mul_eq_one_right (product h y)
    change p y = (Complex.exp (Complex.I * (-Complex.I * l y)) +
      Complex.exp (-(Complex.I * (-Complex.I * l y)))) / 2 ∧
      q y = (Complex.exp (Complex.I * (-Complex.I * l y)) -
        Complex.exp (-(Complex.I * (-Complex.I * l y)))) / (2 * Complex.I)
    rw [e, h1, h2]
    have := Complex.I_ne_zero
    constructor
    · ring
    · field_simp; ring

end

/-- The inclusion of the circle and its real and imaginary part. -/
def re : C(Circle, ℂ) := ⟨fun z => (z : ℂ).re, by fun_prop⟩
def im : C(Circle, ℂ) := ⟨fun z => (z : ℂ).im, by fun_prop⟩

lemma re_im (z : Circle) : re z ^ 2 + im z ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  change ((z : ℂ).re : ℂ) ^ 2 + ((z : ℂ).im : ℂ) ^ 2 = 1
  exact_mod_cast (by nlinarith : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1)

/-- The loop `s ↦ exp(2πis)`. -/
def once : Path (e 0) (e 0) where
  toFun s := e s
  continuous_toFun := ce.comp continuous_subtypeVal
  source' := rfl
  target' := by simp

lemma once_turns : W (sum re im) (sum_ne re_im) once = 1 := by
  have a : Angle (sum re im ∘ once) (fun s => (s : ℝ)) := by
    refine ⟨continuous_subtypeVal, fun s => ?_⟩
    have : (sum re im ∘ once) s = (e s : ℂ) := by
      change ((e s : ℂ).re : ℂ) + Complex.I * ((e s : ℂ).im : ℂ) = _
      rw [mul_comm, Complex.re_add_im]
    rw [this, Circle.norm_coe]
    simp
  have t := turns _ (sum_ne re_im) once a
  have t : (W (sum re im) (sum_ne re_im) once : ℝ) = 1 := by rw [← t]; simp
  exact_mod_cast t

/-- `x.top.sheets.circle-equation.solution`. -/
theorem circleEquation :
    (∀ (Y : Type*) [TopologicalSpace Y] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
      (p q : C(Y, ℂ)) (h : ∀ y, p y ^ 2 + q y ^ 2 = 1),
      -- (a)
      (SimplyConnectedSpace Y → Solvable p q) ∧
      -- (c)
      (Solvable p q ↔ ∀ (y : Y) (α : Path y y), W (sum p q) (sum_ne h) α = 0)) ∧
    -- (b)
    (∀ z, re z ^ 2 + im z ^ 2 = 1) ∧ ¬ Solvable re im := by
  refine ⟨fun Y _ _ _ p q h => ⟨fun _ => (step1 h).2 (Roots.partC _ (sum_ne h)).1,
    (step1 h).trans (Roots.partB _ _)⟩,
    re_im, fun H => ?_⟩
  obtain ⟨l, hl⟩ := (step1 re_im).1 H
  have := (closed_exp (sum re im) (sum_ne re_im) once (g := fun s => l (once s)) (by fun_prop)
    fun s => hl _).1 (by rw [once.source, once.target])
  rw [once_turns] at this
  exact one_ne_zero this

end Arche.Lessons.Next.N4Sheets.CircleEquation

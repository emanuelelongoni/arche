import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack2.Turn

theorem vector (c s r p q : ℝ) (unit : c^2 + s^2 = 1)
    (pos : 0 < r) (first : c*3+s*4 = r) (zero : c*4-s*3 = 0)
    (u : c*5+s*10 = p) (v : c*10-s*5 = q) :
    r = 5 ∧ c = 3/5 ∧ s = 4/5 ∧ p = 11 ∧ q = 2 ∧
    5^2 + 10^2 = p^2 + q^2 := by
  have sq : r^2 = 25 := by
    rw [← first]
    linear_combination 25 * unit - (c*4-s*3) * zero
  have hr : r = 5 := by nlinarith
  refine ⟨hr, by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [← u, ← v]
  linear_combination -125 * unit

abbrev Two := Matrix (Fin 2) (Fin 2) ℝ

theorem alternatives :
    ∃ (G H : Twoˣ) (F : Two), let E := (↑G⁻¹ : Two) * (↑H⁻¹ : Two) * F;
                              E ≠ F ∧ E ≠ (H : Two) * (G : Two) * F ∧
                              E ≠ (↑H⁻¹ : Two) * (↑G⁻¹ : Two) * F := by
  let G : Twoˣ := ⟨!![1,1;0,1], !![1,-1;0,1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two, Matrix.one_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two, Matrix.one_apply]⟩
  let H : Twoˣ := ⟨!![1,0;1,1], !![1,0;-1,1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two, Matrix.one_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_fin_two, Matrix.one_apply]⟩
  refine ⟨G,H,1,?_,?_,?_⟩ <;> intro bad <;>
    have h := congrArg (fun A : Two => A 0 0) bad <;>
    norm_num [G,H,Matrix.mul_fin_two] at h

theorem back {R : Type*} [Ring R] (G H : Rˣ) (A B E F : R)
    (calculation : B = (H : R) * ((G : R) * A) + F) :
    (H : R) * (G : R) * (A + E) = B ↔
      E = (↑G⁻¹ : R) * (↑H⁻¹ : R) * F := by
  rw [calculation, mul_add, mul_assoc (H : R) _ A, add_right_inj]
  constructor
  · intro h
    rw [← h]
    simp [mul_assoc]
  · intro h
    rw [h]
    simp [mul_assoc]

def safe (M : ℝ → ℝ → ℝ × ℝ) : Prop :=
  ∀ x y u v : ℝ, M x y = (u,v) → x^2+y^2 ≤ u^2+v^2

noncomputable def rotate (θ x y : ℝ) : ℝ × ℝ :=
  (Real.cos θ * x - Real.sin θ * y, Real.sin θ * x + Real.cos θ * y)

theorem choices :
    safe (rotate (40 * Real.pi / 180)) ∧ safe (fun x y => (y,x)) ∧
    ¬ safe (fun x y => (x,10*x+y)) ∧ safe (fun x y => (2*x,2*y)) ∧
    (∀ x y : ℝ, (x,10*x+y) = ((1:ℝ),(0:ℝ)) ↔ x = 1 ∧ y = -10) ∧
    (∀ x y : ℝ, (2*x)^2+(2*y)^2 = 4*(x^2+y^2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x y => by ring⟩
  · rintro x y u v h
    unfold rotate at h
    cases h
    apply le_of_eq
    linear_combination -(x^2+y^2) * Real.sin_sq_add_cos_sq (40 * Real.pi / 180)
  · rintro x y u v h
    cases h
    exact le_of_eq (add_comm _ _)
  · intro h
    have := h 1 (-10) 1 0 (by norm_num)
    norm_num at this
  · rintro x y u v h
    cases h
    nlinarith [sq_nonneg x, sq_nonneg y]
  · intro x y
    simp only [Prod.mk.injEq]
    constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx, by linarith⟩

end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack2.Turn

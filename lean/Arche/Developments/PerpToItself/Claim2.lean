import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

set_option autoImplicit false

namespace Arche.Developments.PerpToItself.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.nearest.form.perpendicular-to-itself`, stated in the
sections "A number for two vectors" and "A form is a table".
-/

open Module

/-- The bilinear form on the real plane with the table `0 1 / 1 0`. The certificate shows that
its values are `x₁y₂ + x₂y₁`. -/
noncomputable def b : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  Matrix.toBilin' !![0, 1; 1, 0]

/-- The values of the form. -/
theorem b_apply (x y : Fin 2 → ℝ) : b x y = x 0 * y 1 + x 1 * y 0 := by
  simp [b, Matrix.toBilin'_apply, Fin.sum_univ_two]

/-- `(1, 1)` and `(1, -1)` are linearly independent. -/
theorem linearIndependent : LinearIndependent ℝ ![(![1, 1] : Fin 2 → ℝ), ![1, -1]] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  constructor <;> linarith

/-- The basis `(1, 1)`, `(1, -1)` of the real plane. -/
noncomputable def e : Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent (by simp)

/-- The claim `m2`. -/
theorem certificate :
    -- `b` is the form x₁y₂ + x₂y₁
    (∀ x y : Fin 2 → ℝ, b x y = x 0 * y 1 + x 1 * y 0) ∧
    -- perpendicular to a vector other than 0 are exactly the multiples of its mirror image
    (∀ v : Fin 2 → ℝ, v ≠ 0 → ∀ w, b v w = 0 ↔ ∃ t : ℝ, w = t • ![v 0, -v 1]) ∧
    -- the basis (1, 1), (1, -1), and the Gram matrix of the form in it
    (e 0 = ![1, 1] ∧ e 1 = ![1, -1]) ∧
    (Matrix.of fun i j => b (e i) (e j)) = !![2, 0; 0, -2] ∧
    LinearMap.BilinForm.toMatrix e b = !![2, 0; 0, -2] ∧
    -- the form in the new coordinates
    (∀ x y : Fin 2 → ℝ, b (x 0 • e 0 + x 1 • e 1) (y 0 • e 0 + y 1 • e 1) =
      2 * x 0 * y 0 - 2 * x 1 * y 1) := by
  have e0 : e 0 = ![1, 1] := by simp [e]
  have e1 : e 1 = ![1, -1] := by simp [e]
  have hG : (Matrix.of fun i j => b (e i) (e j)) = !![2, 0; 0, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b_apply, e0, e1] <;> norm_num
  refine ⟨b_apply, fun v hv w => ?_, ⟨e0, e1⟩, hG, ?_, fun x y => ?_⟩
  · rw [b_apply]
    constructor
    · intro h
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [h0, h1])
        have hw : w 0 = 0 := by simpa [h0, h1] using h
        refine ⟨-(w 1 / v 1), ?_⟩
        ext i
        fin_cases i
        · simp [h0, hw]
        · simp [h1]
      · refine ⟨w 0 / v 0, ?_⟩
        ext i
        fin_cases i
        · simp [h0]
        · simp only [Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            smul_eq_mul]
          field_simp
          linarith
    · rintro ⟨t, rfl⟩
      simp
      ring
  · rw [← hG]
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply]
  · rw [b_apply, e0, e1]
    simp
    ring

end Arche.Developments.PerpToItself.Claim2

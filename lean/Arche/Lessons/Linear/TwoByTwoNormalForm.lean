import Mathlib
import Arche.Lessons.Linear.NonsplitTorus

namespace Arche.Lessons.Linear.TwoByTwoNormalForm
open Matrix
variable {F : Type*} [Field F]
local notation "M" => Matrix (Fin 2) (Fin 2) F
local notation "G" => (Matrix (Fin 2) (Fin 2) F)ˣ

-- quoted result: grp.zoo.two-by-two-normal-form, part 1.
-- The columns v, Av are independent for at least one of e₁, e₂, e₁+e₂.
theorem companion (A : M) (ns : ∀ a : F, A ≠ a • (1 : M)) :
    ∃ P : G, A * P.val = P.val * !![0,-A.det;1,A.trace] := by
  let B := fun x y : F => !![x,A 0 0*x+A 0 1*y; y,A 1 0*x+A 1 1*y]
  have h : ∃ x y, (B x y).det ≠ 0 := by
    by_contra! h
    have u := h 1 0
    have v := h 0 1
    have w := h 1 1
    simp [B,det_fin_two] at u v w
    apply ns (A 0 0)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u,v]
    linear_combination w - u + v
  obtain ⟨x,y,hxy⟩ := h
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ hxy, ?_⟩
  change A * B x y = B x y * _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B,Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two,det_fin_two] <;> ring

-- quoted result: grp.zoo.two-by-two-normal-form, part 1 (common companion).
theorem conjugate (A B : G) (ha : ∀ a : F, A.val ≠ a • (1 : M))
    (hb : ∀ a : F, B.val ≠ a • (1 : M))
    (ht : A.val.trace = B.val.trace) (hd : A.val.det = B.val.det) :
    ∃ n : G, n*A*n⁻¹ = B := by
  obtain ⟨P,hP⟩ := companion _ ha
  obtain ⟨Q,hQ⟩ := companion _ hb
  rw [ht,hd] at hP
  have h : P⁻¹*A*P = Q⁻¹*B*Q := by
    apply Units.ext
    simp only [Units.val_mul]
    rw [mul_assoc, mul_assoc (Q⁻¹).val, hP, hQ, ← mul_assoc, ← mul_assoc (Q⁻¹).val,
      ← Units.val_mul, ← Units.val_mul Q⁻¹, inv_mul_cancel, inv_mul_cancel]
  refine ⟨Q*P⁻¹,?_⟩
  calc
    _ = Q*(P⁻¹*A*P)*Q⁻¹ := by group
    _ = B := by rw [h]; group

end Arche.Lessons.Linear.TwoByTwoNormalForm

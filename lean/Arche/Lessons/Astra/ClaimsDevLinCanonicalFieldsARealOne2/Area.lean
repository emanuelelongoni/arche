import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne2.Area

open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℤ
abbrev V := Fin 2 → ℤ

def A : M := !![0, -6; 1, 0]
def B : M := !![0, -3; 2, 0]
def cols (v w : V) : M := !![v 0, w 0; v 1, w 1]
def q (T : M) (v : V) : ℤ := (cols v (T *ᵥ v)).det

theorem formulas (v : V) : q A v = v 0 ^ 2 + 6 * v 1 ^ 2 ∧
    q B v = 2 * v 0 ^ 2 + 3 * v 1 ^ 2 := by
  constructor <;> simp [q, cols, A, B, mulVec, dotProduct, det_fin_two] <;> ring

private theorem lower (v : V) (h : v ≠ 0) : 1 ≤ q A v ∧ 2 ≤ q B v := by
  rw [(formulas v).1,(formulas v).2]
  have p : 0 < v 0 ^ 2 ∨ 0 < v 1 ^ 2 := by
    by_cases hx : v 0 = 0
    · have hy : v 1 ≠ 0 := by
        intro hy
        apply h
        ext i
        fin_cases i <;> assumption
      right; positivity
    · left; positivity
  have := sq_nonneg (v 0)
  have := sq_nonneg (v 1)
  omega

-- The area transformation used in the reading.
private theorem change (P : M) (h : P*A = B*P) (v : V) :
    q B (P *ᵥ v) = P.det * q A v := by
  have hp (w : V) : cols (P *ᵥ v) (P *ᵥ w) = P * cols v w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cols, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  rw [q,q,mulVec_mulVec,← h,← mulVec_mulVec,hp,det_mul]

theorem smallest :
    (|q A ![1,0]| = 1 ∧ |q B ![1,0]| = 2) ∧
    (∀ v : V, v ≠ 0 → 1 ≤ |q A v| ∧ 2 ≤ |q B v|) ∧
    (A^2 = (-6 : ℤ) • (1 : M) ∧ B^2 = (-6 : ℤ) • (1 : M)) ∧
    (∃ P : GL (Fin 2) ℚ, P.val * A.map (Int.cast : ℤ → ℚ) =
      B.map (Int.cast : ℤ → ℚ) * P.val) ∧
    (¬ ∃ P : GL (Fin 2) ℤ, P.val * A = B * P.val) := by
  refine ⟨by decide,?_,by decide,?_,?_⟩
  · intro v hv
    exact ⟨(lower v hv).1.trans (le_abs_self _), (lower v hv).2.trans (le_abs_self _)⟩
  · let P : Matrix (Fin 2) (Fin 2) ℚ := !![1,0;0,2]
    refine ⟨GeneralLinearGroup.mkOfDetNeZero P (by norm_num [P,det_fin_two]),?_⟩
    change P * _ = _ * P
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P,A,B,Matrix.mul_apply,Fin.sum_univ_two]
  · rintro ⟨P,hP⟩
    have unit : P.val.det = 1 ∨ P.val.det = -1 := by
      apply Int.isUnit_iff.mp
      exact IsUnit.of_mul_eq_one P⁻¹.val.det (by rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one])
    have e := change _ hP ![1,0]
    rw [show q A ![1,0] = 1 by decide,mul_one] at e
    by_cases hv : P.val *ᵥ ![1,0] = 0
    · rw [hv,show q B 0 = 0 by decide] at e
      omega
    · have := (lower _ hv).2
      omega

end Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne2.Area

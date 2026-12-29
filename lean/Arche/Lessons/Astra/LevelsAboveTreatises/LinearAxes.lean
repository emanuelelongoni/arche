import Arche.Lessons.Astra.LevelsAboveTreatises.LinearKept

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearAxes

open Matrix LinearKept LinearRods
noncomputable section

def minors (A : Table) :=
  (A 0 0*A 1 1 - A 0 1*A 1 0) + (A 0 0*A 2 2 - A 0 2*A 2 0) +
  (A 1 1*A 2 2 - A 1 2*A 2 1)

lemma cubic (A : Table) (t : ℝ) :
    (A-t • (1:Table)).det = -t^3 + A.trace*t^2 - minors A*t + A.det := by
  simp [minors, trace, Fin.sum_univ_succ, det_fin_three]
  ring

theorem invariants (A P : Table) (hp : P.det ≠ 0) (h : P*A = M*P) :
    A.trace = 9 ∧ minors A = 20 ∧ A.det = 12 := by
  have roots (t : ℝ) (ht : t = 1 ∨ t = 2 ∨ t = 6) :
      -t^3 + A.trace*t^2 - minors A*t + A.det = 0 := by
    rw [← cubic]
    apply mul_left_cancel₀ hp
    rw [← det_mul, mul_sub, h, Matrix.mul_smul, mul_one, mul_zero,
      show M*P - t • P = (M-t • (1:Table))*P by rw [sub_mul, smul_mul_assoc, one_mul],
      det_mul, volume]
    rcases ht with rfl|rfl|rfl <;> norm_num
  have a := roots 1 (by simp)
  have b := roots 2 (by simp)
  have c := roots 6 (by simp)
  constructor
  · linarith
  constructor <;> linarith

theorem coordinates : axes.det ≠ 0 ∧ axes * diagonal ![6,2,1] = M * axes ∧
    axes *ᵥ ![135/4,13/4,1] = ![39,34,26] := by
  refine ⟨by norm_num [axes,det_fin_three], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [axes,M,Matrix.mul_apply,Fin.sum_univ_succ,diagonal_apply]
  · ext i
    fin_cases i <;> norm_num [axes]

def shear : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;0,1]

theorem line (x y t : ℝ) : shear *ᵥ ![x,y] = t • ![x,y] ↔ y = 0 ∧ (x = 0 ∨ t = 1) := by
  simp [shear, funext_iff, Fin.forall_fin_succ]
  constructor
  · rintro ⟨a,b⟩
    have e : y = 0 := by
      by_contra hn
      have ht : t = 1 := mul_right_cancel₀ hn (by linarith : t*y = 1*y)
      rw [ht, one_mul] at a
      exact hn (by linarith)
    refine ⟨e, or_iff_not_imp_left.mpr fun hn => mul_right_cancel₀ hn ?_⟩
    linarith
  · rintro ⟨rfl,rfl|rfl⟩ <;> simp

theorem not_diagonal (P : Matrix (Fin 2) (Fin 2) ℝ) (hp : P.det ≠ 0) (d : Fin 2 → ℝ) :
    P * diagonal d ≠ shear * P := by
  intro h
  have bot (j : Fin 2) : P 1 j = 0 := by
    apply ((line (P 0 j) (P 1 j) (d j)).mp ?_).1
    have a := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 j) h
    have b := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 j) h
    simp [shear, Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply] at a b
    simp [shear, funext_iff, Fin.forall_fin_succ]
    fin_cases j <;> simp_all [mul_comm]
  exact hp (by simp [det_fin_two, bot])

/-- The coefficient comparison also works for repeated roots. -/
theorem similar (A B P : Table) (hp : P.det ≠ 0) (h : P*A = B*P) :
    A.trace = B.trace ∧ minors A = minors B ∧ A.det = B.det := by
  have eq (t : ℝ) :
      -t^3 + A.trace*t^2 - minors A*t + A.det =
      -t^3 + B.trace*t^2 - minors B*t + B.det := by
    rw [← cubic, ← cubic]
    apply mul_left_cancel₀ hp
    rw [← det_mul, mul_sub, h, Matrix.mul_smul, mul_one,
      show B*P - t • P = (B-t • (1:Table))*P by rw [sub_mul, smul_mul_assoc, one_mul],
      det_mul, mul_comm]
  exact ⟨by linarith [eq 0, eq 1, eq (-1)], by linarith [eq 0, eq 1, eq (-1)], by linarith [eq 0]⟩

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearAxes

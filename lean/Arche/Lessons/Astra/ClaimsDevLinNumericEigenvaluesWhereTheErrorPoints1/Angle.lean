import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Angle
open Matrix Real
abbrev V := Fin 2 → ℝ
def A (e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;0,1+e]
def y : V := ![1,1]
def length (v : V) := √(v ⬝ᵥ v)

/-- Acute or right angle to the line spanned by a nonzero v.
The absolute value makes the choice of direction immaterial. -/
def toLine (u v : V) := arccos (|u ⬝ᵥ v| / (length u * length v))

theorem certificate (e : ℝ) (he : 0 < e) :
    length (A e *ᵥ y - y) = e ∧ e ≤ e * length y ∧
    ∀ v : V, v ≠ 0 →
      ((∃ t : ℝ, A e *ᵥ v = t • v) ↔ v 0 = 0 ∨ v 1 = 0) ∧
      ((∃ t : ℝ, A e *ᵥ v = t • v) → toLine y v = π / 4) := by
  have ly : length y = √2 := by norm_num [length,y,dotProduct,Fin.sum_univ_two]
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · have eq : A e *ᵥ y - y = ![0,e] := by
      ext i; fin_cases i <;> simp [A,y]
    rw [eq]
    simpa [length,dotProduct,Fin.sum_univ_two,sq] using sqrt_sq he.le
  · rw [ly]
    exact le_mul_of_one_le_right he.le (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg 2])
  have axes : (∃ t : ℝ, A e *ᵥ v = t • v) ↔ v 0 = 0 ∨ v 1 = 0 := by
    constructor
    · rintro ⟨t,h⟩
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [A,mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
      by_cases hz : v 0 = 0
      · exact Or.inl hz
      have ht : t = 1 := mul_right_cancel₀ hz (by simpa using h0.symm)
      right
      rw [ht] at h1
      exact h1.resolve_left (by linarith)
    · rintro (h|h)
      · refine ⟨1+e, ?_⟩
        ext i; fin_cases i <;> simp [A,mulVec,dotProduct,Fin.sum_univ_two,h]
      · refine ⟨1, ?_⟩
        ext i; fin_cases i <;> simp [A,mulVec,dotProduct,Fin.sum_univ_two,h]
  refine ⟨axes, fun h => ?_⟩
  have leq : length v = |y ⬝ᵥ v| := by
    rcases axes.mp h with h|h <;>
      simp [length,y,dotProduct,Fin.sum_univ_two,h,← sq,sqrt_sq_eq_abs]
  have pos : 0 < length v := by
    apply sqrt_pos.mpr
    rw [dotProduct,Fin.sum_univ_two]
    by_cases hz : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        ext i; fin_cases i <;> simp [hz,h1]
      nlinarith [sq_pos_of_ne_zero h1]
    nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (v 1)]
  unfold toLine
  rw [← leq, ly, show length v / (√2 * length v) = cos (π/4) by
    rw [cos_pi_div_four]
    field_simp
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]]
  exact arccos_cos (by positivity) (by linarith [pi_pos])
end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Angle

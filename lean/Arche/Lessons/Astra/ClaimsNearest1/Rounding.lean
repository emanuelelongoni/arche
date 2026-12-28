import Mathlib
namespace Arche.Lessons.Astra.ClaimsNearest1.Rounding
open MeasureTheory Set Real Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem certificate (u v : E) (s t : ℝ) (m n : ℤ)
    (hm : ∀ i : ℤ, |s-m| ≤ |s-i|) (hn : ∀ j : ℤ, |t-n| ≤ |t-j|) :
    let x := s • u + t • v
    (inner ℝ u v = 0 → ∀ i j : ℤ, ‖x - m • u - n • v‖ ≤ ‖x - i • u - j • v‖) ∧
    ‖x - m • u - n • v‖ ≤ (1/2:ℝ) * (‖u‖ + ‖v‖) := by
  intro x
  have eq (i j : ℤ) : x - i • u - j • v = (s-i) • u + (t-j) • v := by
    rw [sub_smul, sub_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    unfold x
    abel
  constructor
  · intro h i j
    have sq (k l : ℤ) : ‖x-k • u-l • v‖^2 = (|s-k| * ‖u‖)^2 + (|t-l| * ‖v‖)^2 := by
      rw [eq, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h,
        norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      ring
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq, sq]
    exact add_le_add (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hm i)
      (norm_nonneg u)) 2) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (hn j) (norm_nonneg v)) 2)
  · rw [eq, mul_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right ((hm _).trans (abs_sub_round s)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ((hn _).trans (abs_sub_round t)) (norm_nonneg _))

end
end Arche.Lessons.Astra.ClaimsNearest1.Rounding

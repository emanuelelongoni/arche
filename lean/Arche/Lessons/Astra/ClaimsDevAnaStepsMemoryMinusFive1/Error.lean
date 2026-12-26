import Mathlib
open Set

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Error

/-- The order-three Taylor polynomial and the order-two polynomial of the
derivative cancel together in the formula. -/
lemma cancellation (y : ℝ → ℝ) (s : Set ℝ) (h : ℝ) :
    taylorWithinEval y 3 s 0 (2*h) + 4*taylorWithinEval y 3 s 0 h - 5*y 0 -
      h*(4*taylorWithinEval (derivWithin y s) 2 s 0 h + 2*derivWithin y s 0) = 0 := by
  simp only [taylorWithinEval_succ _ 2,taylorWithinEval_succ _ 1,taylorWithinEval_succ _ 0,
    taylor_within_zero_eval,smul_eq_mul,iteratedDerivWithin_succ' (n := 2),
    iteratedDerivWithin_succ' (n := 1),iteratedDerivWithin_one]
  norm_num [Nat.factorial]
  ring

lemma positive {h M : ℝ} (hh : 0 < h) (y : ℝ → ℝ)
    (hy : ContDiffOn ℝ 4 y (Icc 0 (2*h)))
    (bound : ∀ t ∈ Icc 0 (2*h), |iteratedDerivWithin 4 y (Icc 0 (2*h)) t| ≤ M) :
    |y (2*h) + 4*y h - 5*y 0 -
      h*(4*derivWithin y (Icc 0 (2*h)) h + 2*derivWithin y (Icc 0 (2*h)) 0)| ≤
        (16/3)*M*h^4 := by
  have hm : h ∈ Icc 0 (2*h) := ⟨hh.le,by linarith⟩
  have he : 2*h ∈ Icc 0 (2*h) := right_mem_Icc.mpr (by positivity)
  have d : ContDiffOn ℝ 3 (derivWithin y (Icc 0 (2*h))) (Icc 0 (2*h)) :=
    hy.derivWithin (uniqueDiffOn_Icc (by positivity)) (by decide)
  have a := taylor_mean_remainder_bound (n := 3) (C := M) hy he bound
  have b := taylor_mean_remainder_bound (n := 3) (C := M) hy hm bound
  have c := taylor_mean_remainder_bound (n := 2) (C := M) d hm (fun t ht => by
    rw [← iteratedDerivWithin_succ']
    exact bound t ht)
  norm_num only [Nat.factorial,Real.norm_eq_abs,abs_le,sub_zero] at a b c
  have e := cancellation y (Icc 0 (2*h)) h
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left c.1 hh.le, mul_le_mul_of_nonneg_left c.2 hh.le]

theorem error {h M : ℝ} (hh : 0 ≤ h) (y : ℝ → ℝ)
    (hy : ContDiffOn ℝ 4 y (Icc 0 (2*h)))
    (bound : ∀ t ∈ Icc 0 (2*h), |iteratedDerivWithin 4 y (Icc 0 (2*h)) t| ≤ M) :
    |y (2*h) + 4*y h - 5*y 0 -
      h*(4*derivWithin y (Icc 0 (2*h)) h + 2*derivWithin y (Icc 0 (2*h)) 0)| ≤
        (16/3)*M*h^4 := by
  rcases hh.eq_or_lt with rfl|hp
  · norm_num
    ring_nf
  exact positive hp y hy bound

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Error

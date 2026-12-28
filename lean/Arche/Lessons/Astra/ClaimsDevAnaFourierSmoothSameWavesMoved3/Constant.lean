import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved3.Constant

/-- Equal slopes and matching values make all twelve affine expressions the same.
Matching the two ends of the period forces the common slope to vanish. -/
theorem constant (f : ℝ → ℂ) (A B : ℕ → ℂ) (per : Function.Periodic f 1)
    (rep : ∀ i : ℕ, i < 12 → ∀ x : ℝ, (i:ℝ)/12 ≤ x → x < ((i:ℝ)+1)/12 →
      f x = A i + B i * x)
    (join : ∀ i : ℕ, i < 11 →
      A (i+1) + B (i+1) * (((i:ℝ)+1)/12 : ℝ) = A i + B i * (((i:ℝ)+1)/12 : ℝ))
    (seam : A 0 = A 11 + B 11) (slopes : ∀ i : ℕ, i < 11 → B (i+1) = B i) :
    ∀ x, f x = f 0 := by
  have same (i : ℕ) (hi : i < 12) : A i = A 0 ∧ B i = B 0 := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      have step := slopes i (by omega)
      have eq := join i (by omega)
      rw [step] at eq
      obtain ⟨a,b⟩ := ih (by omega)
      exact ⟨(add_right_cancel eq).trans a,step.trans b⟩
  rw [(same 11 (by decide)).1, (same 11 (by decide)).2] at seam
  have flat : B 0 = 0 := add_left_cancel (seam.symm.trans (add_zero _).symm)
  have origin : f 0 = A 0 := by
    simpa using rep 0 (by decide) 0 (by norm_num) (by norm_num)
  intro x
  let y := Int.fract x
  have hy : 0 ≤ y := Int.fract_nonneg _
  have lt : y < 1 := Int.fract_lt_one _
  have fy : f y = f x := by
    simpa only [y, Int.fract, mul_one] using per.sub_int_mul_eq (x := x) ⌊x⌋
  let i := ⌊12*y⌋₊
  have low : (i : ℝ) ≤ 12*y := Nat.floor_le (by positivity)
  have high : 12*y < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi : i < 12 := by exact_mod_cast (show (i : ℝ) < 12 by linarith)
  rw [← fy, rep i hi y (by linarith) (by linarith), (same i hi).1,
    (same i hi).2, flat, zero_mul, add_zero, origin]

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved3.Constant

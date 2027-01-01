import Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Diagonal
open Shared

lemma big (n : ℕ) : 1 ≤ |∑ i ∈ Finset.range (n+1), a i * a (n-i)| := by
  let d (i : ℕ) := Real.sqrt ((i:ℝ)+1)
  have pos (i : ℕ) : 0 < d i := by unfold d; positivity
  have mono : Monotone d := fun i j h =>
    Real.sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr h) _)
  have eq : (∑ i ∈ Finset.range (n+1), a i * a (n-i)) =
      (-1:ℝ)^n * ∑ i ∈ Finset.range (n+1), 1 / (d i * d (n-i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [a,a,div_mul_div_comm,← pow_add,Nat.add_sub_of_le h,mul_one_div]
  rw [eq,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine le_trans ?_ (le_abs_self _)
  calc
    (1:ℝ) = ∑ _i ∈ Finset.range (n+1), 1 / ((n:ℝ)+1) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      field_simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => one_div_le_one_div_of_le (mul_pos (pos _) (pos _)) ?_
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (mul_le_mul (mono h) (mono (Nat.sub_le n i)) (pos _).le (pos _).le).trans_eq
        (Real.mul_self_sqrt (by positivity))

end Arche.Lessons.Astra.ClaimsDevAnaSeriesRearrangementTheHeadStart1.Diagonal

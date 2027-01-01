import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesAbelFadingWeights1.Series

lemma weighted (m : ℕ) (hm : 0 < m) (e : ℕ → ℝ) (per : ∀ i, e (i+m) = e i)
    (bit : ∀ i, e i = 0 ∨ e i = 1) (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    HasSum (fun i : ℕ => (1-x)*x^i*e i) ((1-x)*(∑ i ∈ Finset.range m, e i*x^i)/(1-x^m)) := by
  let f (i : ℕ) := e i * x^i
  have hs : Summable f := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
      (summable_geometric_of_lt_one hx hu)
    · rcases bit i with h|h <;> simp [f,h,pow_nonneg hx]
    · rcases bit i with h|h <;> simp [f,h,pow_nonneg hx]
  have shift (i : ℕ) : f (i+m) = f i * x^m := by
    simp only [f, per, pow_add, mul_assoc]
  have eq := hs.sum_add_tsum_nat_add m
  simp_rw [shift,tsum_mul_right] at eq
  have den := sub_pos.mpr (pow_lt_one₀ hx hu hm.ne')
  have sum : ∑' i, f i = (∑ i ∈ Finset.range m, e i*x^i)/(1-x^m) := by
    rw [eq_div_iff den.ne', mul_sub, mul_one]
    exact sub_eq_iff_eq_add.mpr eq.symm
  rw [mul_div_assoc, ← sum]
  simpa only [f, mul_assoc, mul_comm (e _) (_ ^ _)] using hs.hasSum.mul_left (1-x)

end Arche.Lessons.Astra.ClaimsDevAnaSeriesAbelFadingWeights1.Series

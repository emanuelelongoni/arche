import Mathlib

noncomputable section

open scoped ContDiff
open Filter

namespace Arche.Lessons.Astra.AnaGridComputation3.Smooth

def weight (i : ℕ) : ℝ := Real.exp (- (i : ℝ)^2)

def wave (i : ℕ) (x : ℝ) : ℝ := weight i * Real.cos (2 ^ i * x)

def start (x : ℝ) := ∑' i, wave i x

/-- After any fixed number of differentiations the Gaussian in the index
still dominates the exponential growth of the frequencies. -/
theorem summable_bound (k : ℕ) : Summable (fun i => weight i * ((2:ℝ) ^ i) ^ k) := by
  refine Summable.of_norm_bounded_eventually_nat Real.summable_exp_neg_nat ?_
  filter_upwards [eventually_ge_atTop (k+1)] with i hi
  have h : (k : ℝ) + 1 ≤ i := by exact_mod_cast hi
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  unfold weight
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ Real.exp (- (i : ℝ)^2) * (Real.exp 1 ^ i) ^ k := by gcongr
    _ ≤ Real.exp (-i) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) i)]

theorem summable_weight : Summable weight := by simpa using summable_bound 0

theorem smooth : ContDiff ℝ ∞ start := by
  refine contDiff_tsum (N := ⊤) (f := wave)
    (v := fun k i => weight i * ((2:ℝ) ^ i) ^ k)
    (fun i => by unfold wave; fun_prop) (fun k _ => summable_bound k) ?_
  intro k i x _
  unfold wave
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul Real.contDiff_cos, ← mul_assoc, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by unfold weight; positivity)]
  exact mul_le_of_le_one_right (by unfold weight; positivity)
    (Real.abs_iteratedDeriv_cos_le_one k _)

end Arche.Lessons.Astra.AnaGridComputation3.Smooth

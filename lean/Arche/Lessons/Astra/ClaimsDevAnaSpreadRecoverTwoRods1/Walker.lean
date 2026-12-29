import Mathlib

open Real Filter Topology

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Walker

def P (h : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (x+h) + f (x-h))/2

lemma step (h : ℝ) (n : ℕ) :
    (∀ x, (P h)^[n] (fun y => y^2) x = x^2 + n*h^2) ∧
    (∀ x, (P h)^[n] cos x = cos h ^ n * cos x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    constructor
    · intro x
      rw [Function.iterate_succ_apply', P, ih.1, ih.1, Nat.cast_succ]
      ring
    · intro x
      rw [Function.iterate_succ_apply', P, ih.2, ih.2, cos_add, cos_sub, pow_succ]
      ring

lemma limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => cos (√(2*t/n)) ^ n) atTop (𝓝 (exp (-t))) := by
  let g (n : ℕ) := cos (√(2*t/n)) - 1
  have upper : Tendsto (fun n : ℕ => -t + (t^2 / 6) / n) atTop (𝓝 (-t)) := by
    simpa using (tendsto_const_nhds (x := -t)).add
      (tendsto_const_nhds (x := t^2 / 6) |>.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have lim : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop (𝓝 (-t)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have e : (√(2*t/n)) ^ 2 = 2*t/n := Real.sq_sqrt (by positivity)
      calc
        -t = (n : ℝ) * (1 - (√(2*t/n))^2/2 - 1) := by rw [e]; field_simp; ring
        _ ≤ (n : ℝ) * g n := mul_le_mul_of_nonneg_left
          (sub_le_sub Real.one_sub_sq_div_two_le_cos le_rfl) (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have e : (√(2*t/n)) ^ 2 = 2*t/n := Real.sq_sqrt (by positivity)
      calc
        (n : ℝ)*g n ≤ (n : ℝ)*(1 - (√(2*t/n))^2/2 + (√(2*t/n))^4/24 - 1) :=
          mul_le_mul_of_nonneg_left
            (sub_le_sub (Real.cos_le_one_sub_sq_div_two_add_pow_four _) le_rfl) (by positivity)
        _ = -t + (t^2/6) / n := by
          rw [show (√(2*t/n))^4 = ((√(2*t/n))^2)^2 by ring, e]
          field_simp
          ring
  simpa [g] using Real.tendsto_one_add_pow_exp_of_tendsto lim

theorem certificate :
    (∀ h : ℝ, ∀ n : ℕ, (∀ x, (P h)^[n] (fun y => y^2) x = x^2 + n*h^2) ∧
      (∀ x, (P h)^[n] cos x = cos h ^ n * cos x)) ∧
    ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ => cos (√(2*t/n)) ^ n) atTop (𝓝 (exp (-t))) :=
  ⟨step, limit⟩

end Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Walker

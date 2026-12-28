import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer1.Numbers
noncomputable section
open Real

set_option maxRecDepth 4000 in
theorem hammer :
    let q := (2:ℝ) ^ ((-1:ℝ)/60)
    25 < (1-q^30)/(1-q) ∧ (1-q^30)/(1-q) < 26 ∧ 87 < 1/(1-q) ∧ 1/(1-q) < 88 := by
  intro q
  have eq : q^60 = 1/2 := by
    unfold q
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have pq : 0 < q := by unfold q; positivity
  have l : 0.98851 < q := by
    by_contra! k
    have t := pow_le_pow_left₀ pq.le k 60
    rw [eq] at t
    norm_num at t
  have u : q < 0.98852 := by
    by_contra! k
    have t := pow_le_pow_left₀ (by norm_num) k 60
    rw [eq] at t
    norm_num at t
  have d : 0 < 1-q := by linarith
  have a : 0.706 < q^30 := lt_of_lt_of_le (by norm_num : (0.706:ℝ) < 0.98851^30)
    (pow_le_pow_left₀ (by norm_num) l.le _)
  have b : q^30 < 0.708 := lt_of_le_of_lt (pow_le_pow_left₀ pq.le u.le _) (by norm_num)
  rw [lt_div_iff₀ d,div_lt_iff₀ d,lt_div_iff₀ d,div_lt_iff₀ d]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem beats {w p : ℝ} (hw : 0 < w) (hp : w < p) (h : 2*π/p = 2)
    (g : 2*π/(p-w) = 40) : 2*π/w = 40/19 := by
  rw [div_eq_iff (by linarith : p ≠ 0)] at h
  rw [div_eq_iff (by linarith : p-w ≠ 0)] at g
  rw [div_eq_iff hw.ne']
  linarith
end
end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer1.Numbers

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Wave

noncomputable section
open Real Set Filter Topology
set_option maxHeartbeats 800000
def base (k : ℕ) : ℝ := k * π
def bump (k : ℕ) (t : ℝ) := exp (-((t + base k)^2)) * sin t
def slope (k : ℕ) (t : ℝ) := cos t - 2 * (t + base k) * sin t
lemma bd (k : ℕ) : 0 ≤ base k := by unfold base; positivity
lemma db (k : ℕ) (t : ℝ) :
    HasDerivAt (bump k) (exp (-((t + base k)^2)) * slope k t) t := by
  convert ((((hasDerivAt_id' t).add_const (base k)).pow 2).neg.exp.mul (hasDerivAt_sin t)) using 1
  simp [slope]; ring

lemma compareSlope {x y : ℝ} (k : ℕ) (hx : 0 < x) (hy : y < π) (h : x < y) :
    slope k y * sin x < slope k x * sin y := by
  have a := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (show y-x < π by linarith)
  rw [sin_sub] at a
  have b := mul_pos (mul_pos (sub_pos.mpr h)
    (sin_pos_of_pos_of_lt_pi hx (h.trans hy))) (sin_pos_of_pos_of_lt_pi (hx.trans h) hy)
  unfold slope
  linarith

lemma peakEx (k : ℕ) : ∃ x ∈ Ioo 0 π, slope k x = 0 := by
  apply intermediate_value_Ioo' pi_pos (show Continuous (slope k) by unfold slope; fun_prop).continuousOn
  simp [slope]

def v (k : ℕ) := (peakEx k).choose
lemma vp (k : ℕ) : v k ∈ Ioo 0 π := (peakEx k).choose_spec.1
lemma vz (k : ℕ) : slope k (v k) = 0 := (peakEx k).choose_spec.2
lemma vs (k : ℕ) : 0 < sin (v k) := sin_pos_of_pos_of_lt_pi (vp k).1 (vp k).2

lemma left (k : ℕ) {t : ℝ} (ht : 0 < t) (h : t < v k) : 0 < slope k t := by
  have e := compareSlope k ht (vp k).2 h
  rw [vz, zero_mul] at e
  exact pos_of_mul_pos_left e (vs k).le

lemma right (k : ℕ) {t : ℝ} (ht : t < π) (h : v k < t) : slope k t < 0 := by
  have e := compareSlope k (vp k).1 ht h
  rw [vz, zero_mul] at e
  exact neg_of_mul_neg_left e (vs k).le

#check strictMonoOn_of_deriv_pos
#check strictAntiOn_of_deriv_neg
#check Real.pi_lt_four
#check Real.sin_pi_div_six
#check tendsto_exp_atBot
#check tendsto_natCast_atTop_atTop
#check Set.ncard_biUnion_finset
#check Set.ncard_biUnion
#check Set.ncard_union_eq
end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Wave

import Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Shared
import Arche.Lessons.FourierPointwise.Kernel

/-! Step 4. Rescale the Dirichlet kernel on its first arch. Estimate the reciprocal-sine error only on the open interval, so no artificial value at zero is needed. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Behind

open Set Metric Filter Topology
open scoped unitInterval
open Real Function _root_.MeasureTheory Shared Arche.Lessons.FourierPointwise.Kernel
open Arche.Lessons.FourierPointwise.Shared (D D_cont)
open scoped Classical
set_option maxHeartbeats 650000


lemma reciprocal {v : ℝ} (p : 0 < v) (q : v ≤ π/3) :
    1/sin v - 1/v ≤ π*v/12 := by
  have b := Real.mul_le_sin p.le (by linarith [pi_pos])
  have s : 0 < sin v := lt_of_lt_of_le (by positivity) b
  have u := le_of_abs_le (Real.abs_sub_sin_le v)
  rw [abs_of_pos p] at u
  have k : 2*v ≤ π*sin v := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at b
    linarith
  rw [div_sub_div _ _ s.ne' p.ne',div_le_iff₀ (mul_pos s p)]
  nlinarith only [u,mul_le_mul_of_nonneg_left k (sq_nonneg v)]

def scaled (n : ℕ) (u : ℝ) := D n (u / (freq n * π)) / freq n

lemma rescale (n : ℕ) :
    (∫ u in (0:ℝ)..π, scaled n u) = π * P n (1/freq n) := by
  have hp := freq_pos n
  unfold scaled P
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_div (D n)
    (mul_pos hp pi_pos).ne',zero_div,show π/(freq n * π) = 1/freq n by field_simp,smul_eq_mul]
  field_simp

lemma compare {n : ℕ} (h : 1 ≤ n) {u : ℝ} (x : u ∈ Ioo 0 π) :
    scaled n u - sinc u ≤ π/(12*(freq n)^2) * (u*sin u) := by
  let N := freq n
  have g : 3 ≤ N := freq_ge h
  have p : 0 < N := freq_pos n
  have pu := x.1
  have a : 0 < u/(N*π) := by positivity
  have b : u/(N*π) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [x.2,pi_pos]
  have v : u/N ≤ π/3 := by
    rw [div_le_iff₀ p]
    nlinarith [x.2,pi_pos]
  have c := mul_le_mul_of_nonneg_left (reciprocal (div_pos pu p) v)
    (div_nonneg (Real.sin_pos_of_pos_of_lt_pi pu x.2).le p.le)
  change D n (u/(N*π)) / N - sinc u ≤ π/(12*N^2) * (u*sin u)
  rw [D_quot n a b,show (2*(n:ℝ)+1)*π*(u/(N*π)) = u from mul_div_cancel₀ _ (mul_pos p pi_pos).ne',
    show π*(u/(N*π)) = u/N by field_simp,sinc_of_ne_zero pu.ne']
  calc
    _ = sin u / N * (1/sin (u/N) - 1/(u/N)) := by
      rw [one_div_div]
      have m := Real.sin_pos_of_pos_of_lt_pi (div_pos pu p) (v.trans_lt (by linarith [pi_pos]))
      field_simp
    _ ≤ _ := c.trans_eq (by ring)

lemma moment : (∫ u in (0:ℝ)..π, u*sin u) = π := by
  have d (x : ℝ) : HasDerivAt (fun t => sin t - t * cos t) (x * sin x) x := by
    convert! (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

lemma improve {n : ℕ} (h : 1 ≤ n) :
    π * P n (1/freq n) - S ≤ π^2/(12*(freq n)^2) := by
  have a : Continuous (scaled n) :=
    ((D_cont n).comp (continuous_id.div_const _)).div_const _
  have b : Continuous (fun t => π/(12*(freq n)^2) * (t*sin t)) := by fun_prop
  have c := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) pi_pos.le
    ((a.sub continuous_sinc).intervalIntegrable _ _) (b.intervalIntegrable _ _) (fun _ x => compare h x)
  simp only [Pi.sub_apply] at c
  rw [intervalIntegral.integral_sub (a.intervalIntegrable _ _) (continuous_sinc.intervalIntegrable _ _),
    rescale,intervalIntegral.integral_const_mul,moment] at c
  exact c.trans_eq (by ring)

lemma error_lt (n : ℕ) : π^2/(12*(freq n)^2) < π * peak n := by
  have g : π*((n:ℝ)+1) < 6*(freq n)^2 := by
    unfold freq
    nlinarith [Nat.cast_nonneg (α := ℝ) n,pi_lt_four]
  have p := freq_pos n
  unfold peak
  field_simp
  linarith

theorem after {n : ℕ} (h : 1 ≤ n) {x : ℝ} (a : peak n ≤ x) (b : x ≤ 1/2) : sines n x < S := by
  have k : P n x ≤ P n (1/freq n) := (between n ((peak_pos n).le.trans a) b).2
  rw [sines_eq]
  linarith [mul_le_mul_of_nonneg_left k pi_pos.le,mul_le_mul_of_nonneg_left a pi_pos.le,
    improve h,error_lt n]

end Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Behind

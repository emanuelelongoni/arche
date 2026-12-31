import Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared

/-! # The sawtooth at distances of order one over the number of terms -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Profile

open Set Filter Topology _root_.MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Arche.Lessons.FourierPointwise.Shared Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Shared Gibbs Kernel

def scale (n : ℕ) (v : ℝ) := D n (v/(width n * π)) / width n

lemma bound (n : ℕ) (v : ℝ) : |scale n v| ≤ 1 := by
  rw [scale,abs_div,abs_of_pos (width_pos _),div_le_one (width_pos _)]
  exact D_le n _

lemma eq (n : ℕ) (v : ℝ) :
    scale n v * Real.sinc (v/width n) = Real.sinc v := by
  have p := width_pos n
  by_cases z : v = 0
  · simp [scale,z,D]
    unfold width
    field_simp
    ring
  have d := D_sin n (v/(width n * π))
  change D n _ * _ = Real.sin (width n * π * (v/(width n*π))) at d
  rw [mul_div_cancel₀ _ (by positivity : width n*π ≠ 0),
    show π*(v/(width n*π)) = v/width n by field_simp] at d
  rw [Real.sinc_of_ne_zero z, Real.sinc_of_ne_zero (div_ne_zero z p.ne'),scale,← d]
  field_simp

lemma uniform (a : ℝ) : TendstoUniformlyOn scale Real.sinc atTop (uIcc 0 a) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε e ↦ ?_
  obtain ⟨δ,p,u⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_sinc.continuousAt (x := 0)) ε e
  filter_upwards [(shrinks |a|).eventually (gt_mem_nhds p)] with n h v hv
  have b : |v| ≤ |a| := by
    rcases mem_uIcc.mp hv with b|b
    · simpa using abs_le_max_abs_abs b.1 b.2
    simpa using abs_le_max_abs_abs b.1 b.2
  have w : dist (v / width n) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (width_pos _)]
    exact (div_le_div_of_nonneg_right b (width_pos _).le).trans_lt h
  have c := u w
  rw [Real.dist_eq,Real.sinc_zero] at c
  rw [Real.dist_eq,← eq n v,← mul_sub_one,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bound n v)).trans_lt c

lemma integral_limit (a : ℝ) :
    Tendsto (fun n ↦ ∫ v in (0:ℝ)..a, scale n v) atTop
      (𝓝 (∫ v in (0:ℝ)..a, Real.sin v / v)) := by
  have eqi : (∫ v in (0:ℝ)..a, Real.sin v / v) = ∫ v in (0:ℝ)..a, Real.sinc v := by
    apply intervalIntegral.integral_congr_ae
    have e : ∀ᵐ v : ℝ, v ≠ 0 := ae_iff.mpr (by simp)
    exact e.mono fun v hv _ ↦ (Real.sinc_of_ne_zero hv).symm
  rw [eqi,tendsto_iff_norm_sub_tendsto_zero]
  let b := fun n ↦ ∫ v in (0:ℝ)..a, scale n v - Real.sinc v
  have q (n : ℕ) : b n = (∫ v in (0:ℝ)..a, scale n v) - ∫ v in (0:ℝ)..a, Real.sinc v :=
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by unfold scale; fun_prop) _ _)
      (Real.continuous_sinc.intervalIntegrable _ _)
  simp_rw [← q]
  refine Metric.tendsto_nhds.mpr fun ε e ↦ ?_
  have p : 0 < |a|+1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform a)
    (ε/(|a|+1)) (div_pos e p)] with n hn
  rw [dist_zero_right,norm_norm]
  have z : ‖b n‖ ≤ ε/(|a|+1) * |a-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ by
      rw [← dist_eq_norm,dist_comm]
      exact (hn v (uIoc_subset_uIcc hv)).le
  refine z.trans_lt ?_
  rw [sub_zero, div_mul_eq_mul_div,div_lt_iff₀ p]
  nlinarith

def profile (u : ℝ) := 1/π * ∫ v in (0:ℝ)..(π*u), Real.sin v / v

lemma limit (u : ℝ) : Tendsto (fun n ↦ s n (u/width n)) atTop (𝓝 (profile u)) := by
  have lim := ((integral_limit (π*u)).const_mul (1/π)).sub (shrinks u)
  rw [sub_zero] at lim
  refine lim.congr fun n ↦ ?_
  have p := width_pos n
  have nz : width n * π ≠ 0 := by positivity
  unfold scale
  rw [s_eq,P,intervalIntegral.integral_div, intervalIntegral.integral_comp_div _ nz,
    zero_div,smul_eq_mul,show π*u/(width n * π) = u/width n by field_simp]
  field_simp

@[simp] lemma profile_one : profile 1 = G := by simp [profile,G]


lemma sine_upper {v : ℝ} (p : 0 ≤ v) :
    Real.sin v ≤ v-v^3/6+v^5/120-v^7/5040+v^9/362880 := by
  have P (n : ℕ) (x : ℝ) := hasDerivAt_pow n x
  have c := climb
    (f := fun x ↦ 1-x^2/2+x^4/24-x^6/720+x^8/40320-Real.cos x)
    (f' := fun x ↦ Real.sin x - x+x^3/6-x^5/120+x^7/5040)
    (fun x ↦ HasDerivAt.congr_deriv (((((((P 2 x).div_const 2).const_sub 1).add
      ((P 4 x).div_const 24)).sub ((P 6 x).div_const 720)).add
        ((P 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x)) (by norm_num;ring))
    (by simp) (fun x hx ↦ by linarith [sine_lower hx])
  have t := climb
    (f := fun x ↦ x-x^3/6+x^5/120-x^7/5040+x^9/362880-Real.sin x)
    (f' := fun x ↦ 1-x^2/2+x^4/24-x^6/720+x^8/40320-Real.cos x)
    (fun x ↦ HasDerivAt.congr_deriv ((((((hasDerivAt_id x).sub
      ((P 3 x).div_const 6)).add ((P 5 x).div_const 120)).sub
        ((P 7 x).div_const 5040)).add ((P 9 x).div_const 362880)).sub
          (Real.hasDerivAt_sin x)) (by norm_num;ring))
    (by simp) c
  linarith [t v p]

lemma G_upper : G ≤ 1 - π^2/18 + π^4/600 - π^6/35280 + π^8/3265920 := by
  let f (x : ℝ) := x-x^3/18+x^5/600-x^7/35280+x^9/3265920
  let q (x : ℝ) := 1-x^2/6+x^4/120-x^6/5040+x^8/362880
  have d (x : ℝ) : HasDerivAt f (q x) x := by
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 18)).add
      ((hasDerivAt_pow 5 x).div_const 600)).sub ((hasDerivAt_pow 7 x).div_const 35280)).add
        ((hasDerivAt_pow 9 x).div_const 3265920)) ?_
    norm_num [q]
    ring
  have i : IntervalIntegrable q volume 0 π := Continuous.intervalIntegrable (by unfold q; fun_prop) _ _
  have b := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le quot_int i
    (fun x hx ↦ (div_le_iff₀ hx.1).mpr (by unfold q;linarith [sine_upper hx.1.le]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ d x) i] at b
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1/π)).trans ?_
  unfold f
  apply le_of_eq
  field_simp
  ring

theorem share : 0.08 < G-1/2 ∧ G-1/2 < 0.09 := by
  refine ⟨by linarith [G_big],?_⟩
  have p := Real.pi_lt_d4
  have q := Real.pi_gt_d4
  have a : 9.869 ≤ π^2 := by nlinarith
  have b : π^2 ≤ 9.87 := by nlinarith
  have h4 : π^4 ≤ 9.87^2 := by rw [show (4:ℕ) = 2*2 by rfl,pow_mul];gcongr
  have h6 : 9.869^3 ≤ π^6 := by rw [show (6:ℕ) = 2*3 by rfl,pow_mul];gcongr
  have h8 : π^8 ≤ 9.87^4 := by rw [show (8:ℕ) = 2*4 by rfl,pow_mul];gcongr
  linarith [G_upper]

end Arche.Lessons.Astra.AnaFourierPointwiseCurves1.Profile

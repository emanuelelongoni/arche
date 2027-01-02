import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Sine
open MeasureTheory Filter Topology Set
open scoped Real
open Arche.Lessons.FourierPointwise Kernel Gibbs Shared
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Profile
variable {a : ℝ}

lemma substP (N : ℕ) : P N (a/((2*N+1)*π)) = 1/π * ∫ u in (0:ℝ)..a, D N (u / ((2*N+1)*π)) / (2*N+1) := by
  have c0 : ((2*N+1)*π : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_div _ c0, zero_div, smul_eq_mul, P]
  field_simp

lemma quot_int (ha : 0 < a) : IntervalIntegrable (fun u => Real.sin u / u) volume 0 a := by
  refine (Real.continuous_sinc.intervalIntegrable 0 a).congr_ae ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun u hu => ?_
  rw [uIoc_of_le ha.le] at hu
  exact Real.sinc_of_ne_zero hu.1.ne'

lemma scaled (ha : 0 < a) : Tendsto (fun N : ℕ => P N (a/((2*N+1)*π))) atTop (𝓝 (1/π * ∫ u in (0:ℝ)..a, Real.sin u / u)) := by
  have lim : Tendsto (fun v : ℝ => (Real.sinc v)⁻¹) (𝓝 0) (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto 0).inv₀ (by simp)
    simpa using this
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨η, h0, near⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp lim (ε*π/(2*a)) (by positivity))
  have small : Tendsto (fun N : ℕ => a / (2*N+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
  filter_upwards [small.eventually (gt_mem_nhds h0), small.eventually (gt_mem_nhds (show 0 < π/2 by positivity)), eventually_ge_atTop 1] with N hN hpi hN1
  have n0 : (0:ℝ) < 2*N+1 := by positivity
  have bound : ‖∫ u in (0:ℝ)..a, (D N (u / ((2*N+1)*π)) / (2*N+1) - Real.sin u / u)‖ ≤ ε*π/(2*a) * |a - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [uIoc_of_le ha.le] at hu
    set v := u / (2*N+1) with hv
    have v0 : 0 < v := div_pos hu.1 n0
    have v1 : v < η := lt_of_le_of_lt (div_le_div_of_nonneg_right hu.2 n0.le) hN
    have sm := near (y := v) (by simpa [abs_of_pos v0] using v1)
    rw [Real.sinc_of_ne_zero v0.ne', inv_div, Real.dist_eq] at sm
    have t0 : 0 < u / ((2*N+1)*π) := by have := hu.1; positivity
    have t1 : u / ((2*N+1)*π) ≤ 1/2 := by
      rw [div_lt_iff₀ n0] at hpi
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hu.2]
    have ev : π * (u / ((2*N+1)*π)) = v := by rw [hv]; field_simp
    have sp : 0 < Real.sin v := by rw [← ev]; exact sin_pos t0 t1
    have e : D N (u / ((2*N+1)*π)) / (2*N+1) - Real.sin u / u = Real.sin u / u * (v / Real.sin v - 1) := by
      rw [D_quot N t0 t1, ev, show (2*N+1) * π * (u / ((2*N+1)*π)) = u by field_simp]
      have : u ≠ 0 := hu.1.ne'
      have : Real.sin v ≠ 0 := sp.ne'
      rw [mul_sub, mul_one, hv] at *
      field_simp
    rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have : |Real.sin u / u| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hu.1.ne')]; exact Real.abs_sin_le_abs
    exact (mul_le_of_le_one_left (abs_nonneg _) this).trans sm.le
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (quot_int ha), sub_zero,
    abs_of_pos ha, Real.norm_eq_abs] at bound
  rw [Real.dist_eq, substP, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1/π)]
  calc _ ≤ 1/π * (ε*π/(2*a) * a) := by gcongr
    _ = ε/2 := by field_simp
    _ < ε := half_lt_self he


lemma profile (b : ℝ) (hb : 0 < b) :
    Tendsto (fun N : ℕ => s N (b/(2*N))) atTop
      (𝓝 (1/π * ∫ u in (0:ℝ)..π*b, Real.sin u / u)) := by
  have h := scaled (a := π*b) (by positivity)
  have dz : Tendsto (fun N : ℕ => b / (2*N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have diff : Tendsto (fun N : ℕ => P N (b/(2*N)) - P N (π*b/((2*N+1)*π))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ dz
    filter_upwards [eventually_gt_atTop 0] with N hn
    have hn' : (0:ℝ) < N := by exact_mod_cast hn
    unfold P
    rw [intervalIntegral.integral_interval_sub_left ((D_cont N).intervalIntegrable _ _)
      ((D_cont N).intervalIntegrable _ _)]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2*N+1) (fun t _ => D_le N t)) ?_
    rw [show b/(2*N : ℝ) - π*b/((2*N+1)*π) = b/(2*N)/(2*N+1) by field_simp;ring,
      abs_of_pos (by positivity),mul_div_cancel₀ _ (by positivity)]
  simpa only [sub_add_cancel,zero_add,sub_zero,s_eq] using (diff.add h).sub dz

theorem first : Tendsto (fun N : ℕ => s N (1/(2*N))) atTop (𝓝 G) := by
  simpa [G] using profile 1 one_pos

theorem certificate : (type_of% profile) ∧ (type_of% first) ∧ 0.589 < G ∧ G < 0.590 := by
  obtain ⟨l,u⟩ := Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Sine.decimal
  change 1.8519 < ∫ t in (0:ℝ)..π, Real.sin t / t at l
  change (∫ t in (0:ℝ)..π, Real.sin t / t) < 1.852 at u
  refine ⟨profile,first,?_⟩
  unfold G
  rw [one_div,inv_mul_eq_div]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_d4]
  · rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d4]
end Arche.Lessons.Astra.ClaimsDevAnaFourierGibbsGettingWorse1.Profile

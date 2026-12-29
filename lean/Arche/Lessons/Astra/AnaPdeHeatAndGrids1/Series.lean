import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Series
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail


variable {n k j : ℕ} {a c B r s t z : ℝ} {m l : ℝ → ℝ}

theorem beta_pos (k j : ℕ) : 0 < beta k j := by
  rw [beta,Ring.choose,show q k+j-1-j+1 = q k by ring]
  have h := ascPochhammer_pos j (q k) (q_pos k)
  rw [← Polynomial.ascPochhammer_smeval_eq_eval,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer,nsmul_eq_mul] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem binom (k : ℕ) (hz : |z| < 1) :
    HasSum (fun j => beta k j * z^j) (1 / (1-z)^q k) := by
  have t : z ∈ eball (0:ℝ) 1 := by
    rw [← ENNReal.ofReal_one,Metric.eball_ofReal]
    simpa using hz
  have a := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (q k)).hasSum t
  simpa only [zero_add,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,beta] using! a

theorem series (m : ℝ → ℝ) (sm : Continuous m) (k) (hz : B^2 * |z| < 1) :
    HasSum (fun j => terms B k m j * z^j) (profile B k m z) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 B) sm.continuousOn
  let F (j : ℕ) (s : ℝ) := m s * (beta k j * (s^2*z)^j)
  have f (j : ℕ) : Continuous (F j) := by unfold F;fun_prop
  let bound (j : ℕ) (_s : ℝ) := |C| * (beta k j * (B^2 * |z|)^j)
  have sum := (binom (z := B^2 * |z|) k
    (by rwa [abs_of_nonneg (by positivity)])).summable.mul_left |C|
  have le (s : ℝ) (hs : s ∈ Icc 0 B) : |s^2*z| ≤ B^2 * |z| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (abs_nonneg _)
  have h : HasSum (fun j => ∫ s in Icc (0:ℝ) B, F j s) (profile B k m z) := by
    apply hasSum_integral_of_dominated_convergence bound
    · exact fun j => (f j).aestronglyMeasurable
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      unfold F bound
      rw [norm_mul,norm_mul,Real.norm_eq_abs (beta _ _),abs_of_pos (beta_pos _ _),
        norm_pow,Real.norm_eq_abs (s^2*z)]
      have := beta_pos k j
      exact mul_le_mul ((hC s hs).trans (le_abs_self _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (le s hs) j) this.le)
        (by positivity) (abs_nonneg _)
    · exact Eventually.of_forall fun _ => sum
    · change IntegrableOn (fun _ : ℝ => ∑' j, |C| * (beta k j * (B^2 * |z|)^j)) (Icc 0 B)
      exact integrableOn_const measure_Icc_lt_top.ne
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (binom k ((le s hs).trans_lt hz)).mul_left (m s)
  apply h.congr_fun
  intro j
  unfold terms moment
  rw [← integral_const_mul,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  dsimp only [F]
  rw [pow_mul,mul_pow]
  ring


theorem power_ball (sm : Continuous m) (k) (ha : 0 < a) (h : B^2*a < 1) :
    HasFPowerSeriesOnBall (profile B k m) (.ofScalars ℝ (terms B k m)) 0 (ENNReal.ofReal a) := by
  constructor
  · have hs := (series m sm k (z := a) (by rwa [abs_of_pos ha])).summable.norm
    let d : NNReal := ⟨a,ha.le⟩
    rw [show ENNReal.ofReal a = d from (by change ENNReal.ofReal (d:ℝ) = _;rw [ENNReal.ofReal_coe_nnreal])]
    apply FormalMultilinearSeries.le_radius_of_summable (r := d)
    simpa only [FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,Real.norm_eq_abs a,
      abs_of_pos ha] using! hs
  · exact ENNReal.ofReal_pos.mpr ha
  · intro y hy
    rw [Metric.eball_ofReal,mem_ball_zero_iff,Real.norm_eq_abs] at hy
    have d := series m sm k (z := y)
      ((mul_le_mul_of_nonneg_left hy.le (sq_nonneg B)).trans_lt h)
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] using! d

theorem radius (hb : 0 < B) (hz : |z| < 1 / B^2) :
    ∃ a : ℝ, 0 < a ∧ B^2 * a < 1 ∧ |z| < a := by
  obtain ⟨a,g,r⟩ := exists_between hz
  exact ⟨a,(abs_nonneg z).trans_lt g,by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp r,g⟩

theorem analytic (hb : 0 < B) (sm : Continuous m) (k) (hz : |z| < 1 / B^2) :
    AnalyticAt ℝ (profile B k m) z := by
  obtain ⟨a,ha,h,u⟩ := radius hb hz
  apply (power_ball sm k ha h).analyticOnNhd z
  rwa [Metric.eball_ofReal,mem_ball_zero_iff,Real.norm_eq_abs]

theorem vanish (hb : 0 < B) (sm : Continuous m) (k)
    (h : ∀ᶠ z in 𝓝[>] (0:ℝ), profile B k m z = 0) : ∀ j, moment B m j = 0 := by
  obtain ⟨a,ha,d,_⟩ := radius (z := 0) hb (by rw [abs_zero]; positivity)
  have e := (power_ball sm k ha d).hasFPowerSeriesAt
  have he : profile B k m =ᶠ[𝓝 0] 0 := by
    rcases e.analyticAt.eventually_eq_zero_or_eventually_ne_zero with p|p
    · exact p
    have u := p.filter_mono (nhdsGT_le_nhdsNE _)
    exact (h.and u).exists.elim fun y a => (a.2 a.1).elim
  have z := e.eq_zero_of_eventually he
  rw [FormalMultilinearSeries.ofScalars_series_eq_zero] at z
  intro j
  exact (mul_eq_zero.mp (show beta k j * moment B m j = 0 from congrFun z j)).resolve_left
    (beta_pos _ _).ne'
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Series


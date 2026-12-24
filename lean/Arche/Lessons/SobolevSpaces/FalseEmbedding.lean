import Arche.Lessons.LebesgueMeasure.Polar
import Arche.Lessons.SobolevSpaces.Marcinkiewicz
import Arche.Lessons.SobolevSpaces.Weak

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Arche.Lessons.SobolevSpaces.FalseEmbedding
open Basic

variable {n : ℕ}

/-- `1/e`. -/
def L : ℝ := Real.exp (-1)

lemma L_pos : 0 < L := Real.exp_pos _
lemma L_lt : L < 1 := by rw [L, Real.exp_lt_one_iff]; norm_num

/-- `ln ln (1/r)`. -/
def ψ (r : ℝ) : ℝ := Real.log (Real.log (1 / r))

/-- The function `ln ln (1/|x|)` for `0 < |x| < 1/e`, and `0` elsewhere. -/
def f (x : E n) : ℝ := if 0 < ‖x‖ ∧ ‖x‖ < L then ψ ‖x‖ else 0

/-- The gradient, of length `1/(r ln(1/r))`, with the direction of `-x`. -/
def g (x : E n) : E n :=
  if 0 < ‖x‖ ∧ ‖x‖ < L then (-(1 / (‖x‖ * Real.log (1 / ‖x‖)))) • (‖x‖⁻¹ • x) else 0

lemma log_ge {r : ℝ} (h : 0 < r) (h' : r ≤ L) : 1 ≤ Real.log (1 / r) := by
  rw [one_div, Real.log_inv, le_neg]
  exact (Real.log_le_log h h').trans_eq (Real.log_exp _)

lemma log_gt {r : ℝ} (h : 0 < r) (h' : r < L) : 1 < Real.log (1 / r) := by
  rw [one_div, Real.log_inv, lt_neg]
  exact (Real.log_lt_log h h').trans_eq (Real.log_exp _)

lemma ψ_nonneg {r : ℝ} (h : 0 < r) (h' : r ≤ L) : 0 ≤ ψ r := Real.log_nonneg (log_ge h h')

lemma ψ_L : ψ L = 0 := by simp [ψ, L]

lemma ψ_anti {r s : ℝ} (h : 0 < r) (hrs : r ≤ s) (hs : s ≤ L) : ψ s ≤ ψ r := by
  have hs0 := h.trans_le hrs
  exact Real.log_le_log (by linarith [log_ge hs0 hs])
    (Real.log_le_log (by positivity) (one_div_le_one_div_of_le h hrs))

lemma ψ_deriv {r : ℝ} (h : 0 < r) (h' : r ≤ L) :
    HasDerivAt ψ (-(1 / (r * Real.log (1 / r)))) r := by
  have l := log_ge h h'
  have d1 : HasDerivAt (fun r => Real.log (1 / r)) (-r⁻¹) r := by
    have := (Real.hasDerivAt_log h.ne').neg
    refine this.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp
  refine (d1.log (by linarith)).congr_deriv ?_
  field_simp

/-- The radius where the function has the value `k`. -/
def rad (k : ℕ) : ℝ := Real.exp (-Real.exp k)

lemma rad_pos (k : ℕ) : 0 < rad k := Real.exp_pos _
lemma rad_le (k : ℕ) : rad k ≤ L := by
  rw [rad, L, Real.exp_le_exp, neg_le_neg_iff]; exact Real.one_le_exp (Nat.cast_nonneg k)
lemma ψ_rad (k : ℕ) : ψ (rad k) = k := by simp [ψ, rad]
lemma rad_tendsto : Tendsto rad atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop))

/-! ### The function is unbounded -/

/-- Near `0` the function is greater than any constant, also after a change on a set of
measure zero. -/
lemma unbounded (hn : 0 < n) (C : ℝ) : ¬ ∀ᵐ x : E n, |f x| ≤ C := by
  intro h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (E n) := inferInstance
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have z : ∀ᵐ x : E n, x ∉ Metric.ball (0 : E n) (rad k) := by
    have z0 : ∀ᵐ x : E n, x ≠ 0 := by simp [ae_iff]
    filter_upwards [h, z0] with x hx h0 hb
    rw [mem_ball_zero_iff] at hb
    have p : 0 < ‖x‖ := norm_pos_iff.mpr h0
    have v : f x = ψ ‖x‖ := by unfold f; rw [ite_eq_left ⟨p, hb.trans_le (rad_le k)⟩]
    have := ψ_anti p hb.le (rad_le k)
    rw [ψ_rad] at this
    rw [v] at hx
    linarith [le_abs_self (ψ ‖x‖)]
  exact (Metric.measure_ball_pos volume (0 : E n) (rad_pos k)).ne' (measure_eq_zero_iff_ae_notMem.mpr z)

/-! ### The integrals of the powers -/

/-- The integral of a function of the radius that is zero for `r ≥ 1/e`. -/
lemma radial [Nontrivial (E n)] {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x : E n, (Ioo 0 L).indicator Φ ‖x‖ =
      n * volume (Metric.ball (0 : E n) 1) * ∫⁻ r in Ioo 0 L, ENNReal.ofReal (r ^ (n - 1)) * Φ r := by
  rw [LebesgueMeasure.Polar.radial volume (hΦ.indicator measurableSet_Ioo), finrank_euclideanSpace_fin]
  congr 1
  have s : ∫⁻ r in Ioo 0 L, ENNReal.ofReal (r ^ (n - 1)) * Φ r = ∫⁻ r in Ioi (0:ℝ),
      (Ioo 0 L).indicator (fun r => ENNReal.ofReal (r ^ (n - 1)) * Φ r) r := by
    rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
  rw [s]
  refine lintegral_congr fun r => ?_
  by_cases h : r ∈ Ioo 0 L <;> simp [h]

lemma f_eq (hn : 0 < n) (x : E n) :
    ‖f x‖ₑ ^ (n:ℝ) = (Ioo 0 L).indicator (fun r => ENNReal.ofReal (ψ r ^ (n:ℝ))) ‖x‖ := by
  unfold f
  by_cases h : 0 < ‖x‖ ∧ ‖x‖ < L
  · rw [ite_eq_left h, indicator_of_mem h, ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg (ψ_nonneg h.1 h.2.le), ENNReal.ofReal_rpow_of_nonneg (ψ_nonneg h.1 h.2.le) n.cast_nonneg]
  · rw [ite_eq_right h, indicator_of_notMem h, eNorm_zero, ENNReal.zero_rpow_of_pos (by positivity)]

lemma g_norm {x : E n} (h : 0 < ‖x‖ ∧ ‖x‖ < L) : ‖g x‖ = 1 / (‖x‖ * Real.log (1 / ‖x‖)) := by
  have := log_ge h.1 h.2.le
  unfold g
  rw [ite_eq_left h, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.1.ne', mul_one, norm_neg,
    Real.norm_eq_abs, abs_of_nonneg]
  have := h.1; positivity

lemma g_eq (hn : 0 < n) (x : E n) : ‖g x‖ₑ ^ (n:ℝ) =
    (Ioo 0 L).indicator (fun r => ENNReal.ofReal ((1 / (r * Real.log (1 / r))) ^ (n:ℝ))) ‖x‖ := by
  by_cases h : 0 < ‖x‖ ∧ ‖x‖ < L
  · have := log_ge h.1 h.2.le
    have p := h.1
    rw [indicator_of_mem h, ← ofReal_norm, g_norm h, ENNReal.ofReal_rpow_of_nonneg (by positivity) n.cast_nonneg]
  · rw [indicator_of_notMem h]
    unfold g
    rw [ite_eq_right h, eNorm_zero, ENNReal.zero_rpow_of_pos (by positivity)]

lemma ψ_measurable : Measurable ψ := by unfold ψ; fun_prop

lemma f_measurable : Measurable (f : E n → ℝ) := by
  unfold f
  refine Measurable.ite ?_ (ψ_measurable.comp measurable_norm) measurable_const
  exact measurable_norm measurableSet_Ioo

lemma g_measurable : Measurable (g : E n → E n) := by
  unfold g
  refine Measurable.ite (measurable_norm measurableSet_Ioo) ?_ measurable_const
  fun_prop

/-- The integral of `|f|^n` is finite, as the logarithm grows more slowly than any power. -/
lemma f_mem (hn : 2 ≤ n) : MemLp (f : E n → ℝ) n volume := by
  have n0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  have : Nontrivial (E n) := inferInstance
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by exact_mod_cast n0.ne') (by simp)
    f_measurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, f_eq n0]
  rw [radial (by have := ψ_measurable; fun_prop)]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ?_
  have nn : (0:ℝ) < n := by positivity
  calc _ ≤ ∫⁻ r in Ioo 0 L, ENNReal.ofReal (2 ^ (n:ℝ)) * ENNReal.ofReal (r ^ ((n:ℝ) / 2 - 1)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        have r0 : 0 < r := hr.1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have b : ψ r ≤ 2 * r ^ (-(1/2) : ℝ) := by
          have l := log_ge r0 hr.2.le
          have h1 : ψ r ≤ Real.log (1 / r) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          have h2 := Real.log_le_rpow_div (x := 1 / r) (by positivity) (by norm_num : (0:ℝ) < 1/2)
          rw [one_div r, Real.inv_rpow r0.le, ← Real.rpow_neg r0.le] at h2
          rw [one_div r] at h1
          linarith
        calc _ ≤ r ^ (n - 1) * (2 * r ^ (-(1/2) : ℝ)) ^ (n:ℝ) := by
              gcongr; exact ψ_nonneg r0 hr.2.le
          _ = _ := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul r0.le, ← Real.rpow_natCast,
                mul_left_comm, ← Real.rpow_add r0, Nat.cast_sub n0]
              congr 2; push_cast; ring
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          Marcinkiewicz.below (by linarith) L_pos.le]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The integral of `|∇f|^n`, with the substitution `s = ln (1/r)`. The area of the unit sphere
is `n` times the volume of the ball. -/
lemma g_integral (hn : 2 ≤ n) : ∫⁻ x : E n, ‖g x‖ₑ ^ (n:ℝ) =
    n * volume (Metric.ball (0 : E n) 1) * ENNReal.ofReal (1 / (n - 1)) := by
  have n0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  have : Nontrivial (E n) := inferInstance
  have n1 : (2:ℝ) ≤ n := by exact_mod_cast hn
  simp only [g_eq n0]
  rw [radial (by fun_prop)]
  congr 1
  have im : (fun s : ℝ => Real.exp (-s)) '' Ioi 1 = Ioo 0 L := by
    ext r
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (neg_lt_neg hs)⟩
    · intro hr
      refine ⟨-Real.log r, ?_, by simp [Real.exp_log hr.1]⟩
      simpa using log_gt hr.1 hr.2
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun s => -Real.exp (-s)) measurableSet_Ioi
    (fun s _ => by simpa using ((hasDerivAt_neg s).exp).hasDerivWithinAt)
    (fun s _ t _ h => by simpa using h)]
  calc _ = ∫⁻ s in Ioi (1:ℝ), ENNReal.ofReal (s ^ (-(n:ℝ))) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have s0 : 0 < s := one_pos.trans hs
        have e0 := Real.exp_pos (-s)
        rw [abs_neg, abs_of_pos e0, one_div (Real.exp (-s)), Real.log_inv, Real.log_exp, neg_neg,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul e0.le]
        congr 1
        rw [Real.rpow_natCast, Real.rpow_neg s0.le, Real.rpow_natCast, div_pow, mul_pow, one_pow]
        have : Real.exp (-s) ^ n = Real.exp (-s) ^ (n - 1) * Real.exp (-s) := by
          rw [← pow_succ, Nat.sub_add_cancel n0]
        rw [this]; field_simp
    _ = _ := by
        rw [Marcinkiewicz.beyond (by linarith) one_pos, Real.one_rpow]
        congr 2; ring

lemma g_mem (hn : 2 ≤ n) : MemLp (g : E n → E n) n volume := by
  have n0 : 0 < n := by omega
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by exact_mod_cast n0.ne') (by simp)
    g_measurable.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast]
  rw [g_integral hn]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ENNReal.ofReal_lt_top

/-! ### The truncated functions -/

/-- The radius, cut to the interval from `rad k` to `1/e`. -/
def clamp (k : ℕ) (r : ℝ) : ℝ := min (max r (rad k)) L

lemma clamp_mem (k : ℕ) (r : ℝ) : clamp k r ∈ Icc (rad k) L :=
  ⟨le_min (le_max_right _ _) (rad_le k), min_le_right _ _⟩

/-- `min(f, k)`, as a continuous function. -/
def F (k : ℕ) (x : E n) : ℝ := ψ (clamp k ‖x‖)

/-- The gradient of the truncated function. -/
def G (k : ℕ) (x : E n) : E n := if rad k < ‖x‖ then g x else 0

/-- The truncated functions satisfy a Lipschitz condition. -/
lemma F_lipschitz (k : ℕ) : ∃ C, LipschitzWith C (F k : E n → ℝ) := by
  have h : LipschitzOnWith (1 / rad k).toNNReal ψ (Icc (rad k) L) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun r hr => (ψ_deriv ((rad_pos k).trans_le hr.1) hr.2).hasDerivWithinAt) fun r hr => ?_
    have r0 := (rad_pos k).trans_le hr.1
    have l := log_ge r0 hr.2
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by have := rad_pos k; positivity), norm_neg,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine one_div_le_one_div_of_le (rad_pos k) (hr.1.trans ?_)
    nlinarith
  have c : LipschitzWith 1 fun x : E n => clamp k ‖x‖ := (lipschitzWith_one_norm.max_const _).min_const _
  refine ⟨(1 / rad k).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  refine (h.dist_le_mul _ (clamp_mem k _) _ (clamp_mem k _)).trans ?_
  gcongr
  simpa using c.dist_le_mul x y

lemma norm_deriv {x : E n} (h : x ≠ 0) : HasFDerivAt (fun x : E n => ‖x‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have p := norm_pos_iff.mpr h
  have := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at this
  refine this.congr_fderiv ?_
  ext y; simp; field_simp

/-- Outside of two spheres the derivative of the truncated function is the ordinary one. -/
lemma F_deriv (k : ℕ) {x : E n} (h1 : ‖x‖ ≠ rad k) (h2 : ‖x‖ ≠ L) (i : Fin n) :
    lineDeriv ℝ (F k) x (unit i) = G k x i := by
  have cn : ContinuousAt (fun x : E n => ‖x‖) x := continuous_norm.continuousAt
  have const (c : ℝ) (h : F k =ᶠ[𝓝 x] fun _ => c) : lineDeriv ℝ (F k) x (unit i) = 0 := by
    rw [((hasFDerivAt_const c x).congr_of_eventuallyEq h).hasLineDerivAt _ |>.lineDeriv]; rfl
  rcases lt_or_gt_of_ne h1 with h | h
  · rw [const (ψ (rad k)), G, ite_eq_right (not_lt.mpr h.le)]; · rfl
    filter_upwards [cn.eventually (gt_mem_nhds h)] with y hy
    rw [F, clamp, max_eq_right (le_of_lt hy), min_eq_left (rad_le k)]
  rcases lt_or_gt_of_ne h2 with h' | h'
  · have p : 0 < ‖x‖ := (rad_pos k).trans h
    have e : F k =ᶠ[𝓝 x] fun y => ψ ‖y‖ := by
      filter_upwards [cn.eventually (lt_mem_nhds h), cn.eventually (gt_mem_nhds h')] with y hy hy'
      rw [F, clamp, max_eq_left (le_of_lt hy), min_eq_left (le_of_lt hy')]
    have d := ((ψ_deriv p h'.le).comp_hasFDerivAt x (norm_deriv (norm_pos_iff.mp p))).congr_of_eventuallyEq e
    rw [(d.hasLineDerivAt (unit i)).lineDeriv, G, ite_eq_left h, g, ite_eq_left ⟨p, h'⟩]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  · rw [const (ψ L), G, ite_eq_left h, g, ite_eq_right fun k => (not_lt.mpr h'.le) k.2]; · rfl
    filter_upwards [cn.eventually (lt_mem_nhds h')] with y hy
    rw [F, clamp, min_eq_right ((le_of_lt hy).trans (le_max_left _ _))]

/-- The gradient of the truncated function is its weak gradient: integration by parts for
Lipschitz functions. -/
lemma F_weak (k : ℕ) (i : Fin n) : WeakDeriv univ i (F k) (fun x => G k x i) := by
  intro φ hφ
  obtain ⟨C, hC⟩ := F_lipschitz (n := n) k
  obtain ⟨D, hD⟩ := hφ.smooth.lipschitzWith_of_hasCompactSupport hφ.compact (by simp)
  have key := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hC hD hφ.compact (unit i)
  have ae : ∀ᵐ x : E n, lineDeriv ℝ (F k) x (unit i) = G k x i := by
    have s (r : ℝ) (hr : 0 < r) : ∀ᵐ x : E n, ‖x‖ ≠ r := by
      have := Measure.addHaar_sphere_of_ne_zero (volume : Measure (E n)) 0 hr.ne'
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with x hx h
      exact hx (by simpa using h)
    filter_upwards [s _ (rad_pos k), s _ L_pos] with x h1 h2
    exact F_deriv k h1 h2 i
  have e : ∫ x : E n, G k x i * φ x = ∫ x : E n, lineDeriv ℝ (F k) x (unit i) * φ x :=
    integral_congr_ae (by filter_upwards [ae] with x hx; rw [hx])
  rw [Measure.restrict_univ, e, key, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have d := (hφ.smooth.differentiable (by simp)).differentiableAt (x := x)
  simp only [d.lineDeriv_eq_fderiv, map_neg, partial']
  ring

/-! ### The limit -/

/-- The truncated function with the value `0` at the point `0`. -/
def F' (k : ℕ) (x : E n) : ℝ := if x = 0 then 0 else F k x

lemma F_ae (hn : 0 < n) (k : ℕ) : (F k : E n → ℝ) =ᵐ[volume] F' k := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (E n) := inferInstance
  have z0 : ∀ᵐ x : E n, x ≠ 0 := by simp [ae_iff]
  filter_upwards [z0] with x hx
  rw [F', ite_eq_right hx]

lemma F'_meas (k : ℕ) : Measurable (F' k : E n → ℝ) := by
  obtain ⟨C, hC⟩ := F_lipschitz (n := n) k
  exact Measurable.ite (measurableSet_singleton 0) measurable_const hC.continuous.measurable

lemma G_meas (k : ℕ) : Measurable (G k : E n → E n) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm) g_measurable measurable_const

/-- Outside of the ball with the radius `rad k` nothing is changed, and inside the truncated
function lies between `0` and `f`. -/
lemma F'_spec (k : ℕ) (x : E n) : (rad k < ‖x‖ → F' k x = f x) ∧ 0 ≤ F' k x ∧ F' k x ≤ f x := by
  by_cases h0 : x = 0
  · subst h0
    have := rad_pos k
    simp [F', f, not_lt.mpr this.le]
  have p := norm_pos_iff.mpr h0
  have e : F' k x = F k x := ite_eq_right h0
  have nonneg : 0 ≤ F k x := ψ_nonneg ((rad_pos k).trans_le (clamp_mem k _).1) (clamp_mem k _).2
  rcases le_or_gt L ‖x‖ with h | h
  · have v : F k x = 0 := by rw [F, clamp, min_eq_right (h.trans (le_max_left _ _)), ψ_L]
    have w : f x = 0 := ite_eq_right fun k => (not_lt.mpr h) k.2
    rw [e, v, w]; simp
  have w : f x = ψ ‖x‖ := ite_eq_left ⟨p, h⟩
  rw [e, w]
  refine ⟨fun hr => ?_, nonneg, ?_⟩
  · rw [F, clamp, max_eq_left hr.le, min_eq_left h.le]
  · exact ψ_anti p (le_min (le_max_left _ _) h.le) (clamp_mem k _).2

lemma eventually_rad {x : E n} (h : x ≠ 0) : ∀ᶠ k in atTop, rad k < ‖x‖ :=
  rad_tendsto.eventually (gt_mem_nhds (norm_pos_iff.mpr h))

/-- The function lies in `W^{1,n}`. -/
theorem hasGrad (hn : 2 ≤ n) : HasGrad (univ : Set (E n)) n f g := by
  have n0 : 0 < n := by omega
  have : Fact ((1:ℝ≥0∞) ≤ n) := ⟨by exact_mod_cast n0⟩
  have mf := f_mem hn
  have mg := g_mem hn
  have Gle (k : ℕ) (x : E n) : ‖G k x‖ ≤ ‖g x‖ := by unfold G; split_ifs <;> simp
  have hk (k : ℕ) : HasGrad (univ : Set (E n)) n (F' k) (G k) := by
    refine HasGrad.congr (f := F k) (g := G k) ⟨?_, ?_, F_weak k⟩ ?_ .rfl
    · rw [Measure.restrict_univ]
      refine MemLp.ae_eq (F_ae n0 k).symm (mf.of_le (F'_meas k).aestronglyMeasurable (.of_forall fun x => ?_))
      have := F'_spec k x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg this.2.1, abs_of_nonneg (this.2.1.trans this.2.2)]
      exact this.2.2
    · rw [Measure.restrict_univ]
      exact mg.of_le (G_meas k).aestronglyMeasurable (.of_forall (Gle k))
    · rw [Measure.restrict_univ]; exact F_ae n0 k
  refine HasGrad.of_limit hk (by rwa [Measure.restrict_univ]) (by rwa [Measure.restrict_univ])
    (sobTendsto_iff.mpr ⟨?_, ?_⟩)
  · rw [Measure.restrict_univ]
    refine Weak.dominated (by simp) mf (fun k => ((F'_meas k).sub f_measurable).aestronglyMeasurable)
      (fun k x => ?_) fun x => ?_
    · have := F'_spec k x
      rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith),
        abs_of_nonneg (this.2.1.trans this.2.2)]
      linarith
    · by_cases h : x = 0
      · refine tendsto_const_nhds.congr fun k => ?_
        have := F'_spec k x
        subst h
        simp [F', f]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_rad h] with k hk
        rw [Pi.sub_apply, (F'_spec k x).1 hk, sub_self]
  · rw [Measure.restrict_univ]
    refine Weak.dominated (by simp) mg (fun k => ((G_meas k).sub g_measurable).aestronglyMeasurable)
      (fun k x => ?_) fun x => ?_
    · rw [Pi.sub_apply]; unfold G; split_ifs <;> simp
    · by_cases h : x = 0
      · refine tendsto_const_nhds.congr fun k => ?_
        subst h
        simp [G, g]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_rad h] with k hk
        rw [Pi.sub_apply, G, ite_eq_left hk, sub_self]

/-- ana.sobolev.false-embedding.witness. The function `ln ln (1/|x|)` lies in `W^{1,n}(ℝⁿ)`, the
integral of the power of its gradient is `σ/(n-1)`, where the area `σ` of the unit sphere is `n`
times the volume of the unit ball, and it is not bounded outside of any set of measure zero. -/
theorem witness (hn : 2 ≤ n) : HasGrad (univ : Set (E n)) n f g ∧
    ∫⁻ x : E n, ‖g x‖ₑ ^ (n:ℝ) =
      n * volume (Metric.ball (0 : E n) 1) * ENNReal.ofReal (1 / (n - 1)) ∧
    ∀ C : ℝ, ¬ ∀ᵐ x : E n, |f x| ≤ C :=
  ⟨hasGrad hn, g_integral hn, unbounded (by omega)⟩

/-- The refuted claim, for every dimension `n ≥ 2`. -/
theorem refuted (hn : 2 ≤ n) : ¬ ∀ (u : E n → ℝ) (v : E n → E n), HasGrad univ n u v →
    ∃ C : ℝ, ∀ᵐ x : E n, |u x| ≤ C := fun h => by
  obtain ⟨C, hC⟩ := h f g (hasGrad hn)
  exact (witness hn).2.2 C hC

end Arche.Lessons.SobolevSpaces.FalseEmbedding

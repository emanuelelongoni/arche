import Arche.Lessons.Asymptotics.VanDerCorput
import Arche.Lessons.Multipliers.Interpolation
import Arche.Lessons.Transform.Plancherel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The operators on slices

Step 3 of `ana.restriction.stein-tomas.proof`: the kernel of an arc decreases like `|τ|^(-1/2)`, and
with Plancherel's theorem and interpolation this bounds the operators `A_τ` from `L^(6/5)` to `L⁶`.
-/

open MeasureTheory Set Filter Complex
open scoped ENNReal NNReal Topology FourierTransform Real ContDiff

namespace Arche.Lessons.Multipliers.Slices
noncomputable section
open Interpolation Asymptotics.VanDerCorput

/-- The upper half of the circle is the graph of `ψ`. -/
def ψ (s : ℝ) : ℝ := √(1 - s ^ 2)

/-- The cut-off function: `1` for `s² ≤ 1/2`, and `0` for `|s| ≥ 4/5`. -/
def χ (s : ℝ) : ℝ := Real.smoothTransition ((16 / 25 - s ^ 2) / (7 / 50))

lemma χ_smooth : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

lemma χ_cont : Continuous χ := χ_smooth.continuous

lemma χ_mem (s : ℝ) : χ s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma χ_one {s : ℝ} (h : s ^ 2 ≤ 1 / 2) : χ s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

lemma χ_end {s : ℝ} (h : s ^ 2 = 16 / 25) : χ s = 0 := by
  rw [χ, h]; norm_num [Real.smoothTransition.zero]

lemma χ_mono {s t : ℝ} (h : t ^ 2 ≤ s ^ 2) : χ s ≤ χ t :=
  Real.smoothTransition.monotone (by gcongr)

/-- `∫ |χ'| = 2`, because `χ` is monotone on the two halves. -/
lemma χ_var : ∫ s in (-(4 / 5) : ℝ)..(4 / 5), |deriv χ s| = 2 := by
  have d (s : ℝ) : HasDerivAt χ (deriv χ s) s := (χ_smooth.differentiable (by simp) s).hasDerivAt
  have c : Continuous (deriv χ) := χ_smooth.continuous_deriv (by simp)
  have i (a b : ℝ) : IntervalIntegrable (fun s => |deriv χ s|) volume a b :=
    c.abs.intervalIntegrable a b
  have z : χ 0 = 1 := χ_one (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i _ 0) (i 0 _),
    variation (by norm_num) (fun x _ => (d x).hasDerivWithinAt) c.continuousOn
      (.inl fun a ha b hb h => χ_mono (by nlinarith [ha.1, ha.2, hb.1, hb.2])),
    variation (by norm_num) (fun x _ => (d x).hasDerivWithinAt) c.continuousOn
      (.inr fun a ha b hb h => χ_mono (by nlinarith [ha.1, ha.2, hb.1, hb.2])),
    z, χ_end (by norm_num), χ_end (by norm_num)]
  norm_num

/-- `e^(-2πi(us + τψ(s)))`. -/
def ph (u τ s : ℝ) : ℂ := cexp (↑(-(2 * π * (u * s + τ * ψ s))) * I)

/-- The kernel `k(u, τ)`. -/
def k (u τ : ℝ) : ℂ := ∫ s in (-(4 / 5) : ℝ)..(4 / 5), (χ s : ℂ) * ph u τ s

lemma ph_norm (u τ s : ℝ) : ‖ph u τ s‖ = 1 := norm_exp_ofReal_mul_I _

lemma ψ_cont : Continuous ψ := by unfold ψ; fun_prop

lemma ph_cont : Continuous fun z : (ℝ × ℝ) × ℝ => ph z.1.1 z.1.2 z.2 := by
  have := ψ_cont
  unfold ph; fun_prop

lemma k_cont : Continuous fun z : ℝ × ℝ => k z.1 z.2 := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have := ph_cont
  have := χ_cont
  fun_prop

lemma k_bdd (u τ : ℝ) : ‖k u τ‖ ≤ 8 / 5 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun s _ => ?_).trans
    (by norm_num [abs_of_pos])
  rw [norm_mul, ph_norm, mul_one, norm_real, Real.norm_of_nonneg (χ_mem s).1]
  exact (χ_mem s).2

/-- The decrease of the kernel, from `ana.asymptotics.van-der-corput` (c). -/
lemma k_decay (u : ℝ) {τ : ℝ} (hτ : τ ≠ 0) : ‖k u τ‖ ≤ 16 / √(2 * π * |τ|) := by
  have pos {s : ℝ} (hs : s ∈ Icc (-(4 / 5) : ℝ) (4 / 5)) : 0 < 1 - s ^ 2 := by
    nlinarith [hs.1, hs.2]
  have dψ {s : ℝ} (hs : s ∈ Icc (-(4 / 5) : ℝ) (4 / 5)) : HasDerivAt ψ (-s / √(1 - s ^ 2)) s := by
    have a : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s := by
      simpa using ((hasDerivAt_id s).pow 2).const_sub 1
    refine (a.sqrt (pos hs).ne').congr_deriv ?_
    have := Real.sqrt_pos.2 (pos hs)
    field_simp
  have dd {s : ℝ} (hs : s ∈ Icc (-(4 / 5) : ℝ) (4 / 5)) :
      HasDerivAt (fun s => -(2 * π * (u + τ * (-s / √(1 - s ^ 2)))))
        (2 * π * τ / √(1 - s ^ 2) ^ 3) s := by
    have q := Real.sqrt_pos.2 (pos hs)
    have b := (((hasDerivAt_neg s).div (dψ hs) q.ne').const_mul τ).const_add u
    refine ((b.const_mul (2 * π)).neg).congr_deriv ?_
    have r : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (pos hs).le
    simp only [ψ]
    field_simp
    rw [r]; ring
  have dp {s : ℝ} (hs : s ∈ Icc (-(4 / 5) : ℝ) (4 / 5)) :
      HasDerivAt (fun s => -(2 * π * (u * s + τ * ψ s)))
        (-(2 * π * (u + τ * (-s / √(1 - s ^ 2))))) s := by
    have a : HasDerivAt (fun s : ℝ => u * s) u s := by simpa using (hasDerivAt_id s).const_mul u
    exact ((a.add ((dψ hs).const_mul τ)).const_mul (2 * π)).neg
  have ce : ContinuousOn (fun s : ℝ => 2 * π * τ / √(1 - s ^ 2) ^ 3) (Icc (-(4 / 5)) (4 / 5)) := by
    have c : Continuous fun s : ℝ => √(1 - s ^ 2) := by fun_prop
    exact continuousOn_const.div (c.pow 3).continuousOn fun s hs =>
      (pow_pos (Real.sqrt_pos.2 (pos hs)) 3).ne'
  have be (s : ℝ) (hs : s ∈ Icc (-(4 / 5) : ℝ) (4 / 5)) :
      2 * π * |τ| ≤ |2 * π * τ / √(1 - s ^ 2) ^ 3| := by
    have q := Real.sqrt_pos.2 (pos hs)
    have q1 : √(1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg s])
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity), abs_of_pos (pow_pos q 3)]
    rw [le_div_iff₀ (pow_pos q 3)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ q.le q1)
  have dg (s : ℝ) : HasDerivAt (fun s => (χ s : ℂ)) ((deriv χ s : ℝ) : ℂ) s :=
    ((χ_smooth.differentiable (by simp) s).hasDerivAt).ofReal_comp
  have cg : Continuous fun s => ((deriv χ s : ℝ) : ℂ) :=
    continuous_ofReal.comp (χ_smooth.continuous_deriv (by simp))
  have m0 : 0 < 2 * π * |τ| := by have := abs_pos.2 hτ; positivity
  have main := amplitude (by norm_num) m0 (fun s hs => (dp hs).hasDerivWithinAt)
    (fun s hs => (dd hs).hasDerivWithinAt) ce be (fun s _ => (dg s).hasDerivWithinAt) cg.continuousOn
  refine main.trans_eq ?_
  simp only [norm_real, Real.norm_eq_abs]
  rw [χ_end (by norm_num), χ_var]
  norm_num
  ring

/-- `(A_τ h)(v) = ∫ k(u - v, τ) h(u) du`. -/
def A (τ : ℝ) (h : ℝ → ℂ) (v : ℝ) : ℂ := ∫ u, k (u - v) τ * h u

lemma A_op (τ : ℝ) (h : ℝ → ℂ) : A τ h = op (fun u v => k (u - v) τ) volume h := rfl

lemma k_meas (τ : ℝ) : Measurable (Function.uncurry fun u v : ℝ => k (u - v) τ) := by
  have := k_cont
  exact (this.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1 - z.2, τ))).measurable

lemma fcont {f : ℝ → ℂ} (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) h

/-- Plancherel's theorem. -/
lemma planch {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  obtain ⟨F, -, -, -, iso, eq⟩ := Transform.Plancherel.extension
  rw [← eLpNorm_congr_ae (eq f h1 h2), ← Lp.eNorm_def, ← eLpNorm_congr_ae h2.coeFn_toLp,
    ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm, iso]

/-- `A_τ` is a multiplier with the values `χ e^(-2πiτψ)`, whose absolute value is at most `1`. -/
lemma A_two (τ : ℝ) {h : ℝ → ℂ} (h1 : Integrable h) (h2 : MemLp h 2) :
    eLpNorm (A τ h) 2 volume ≤ eLpNorm h 2 volume := by
  let J := Ioc (-(4 / 5) : ℝ) (4 / 5)
  let b : ℝ → ℂ := J.indicator fun s => (χ s : ℂ) * ph 0 τ s * 𝓕 h s
  have cF : Continuous (𝓕 h) := fcont h1
  have cph (u : ℝ) : Continuous (ph u τ) := by
    have := ψ_cont
    unfold ph; fun_prop
  have cb : Continuous fun s => (χ s : ℂ) * ph 0 τ s * 𝓕 h s := by
    have := χ_cont; have := cph 0; fun_prop
  have mJ : MeasurableSet J := measurableSet_Ioc
  have bb (s) : ‖b s‖ ≤ ‖𝓕 h s‖ := by
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_mul, norm_mul, ph_norm, mul_one, norm_real, Real.norm_of_nonneg (χ_mem s).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ_mem s).2
  have mb : AEStronglyMeasurable b := (cb.stronglyMeasurable.indicator mJ).aestronglyMeasurable
  have F2 : eLpNorm (𝓕 h) 2 volume = eLpNorm h 2 volume := planch h1 h2
  have b2 : MemLp b 2 := by
    refine MemLp.mono (g := 𝓕 h) ?_ mb (.of_forall bb)
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), F2]
    exact h2.eLpNorm_lt_top
  have b1 : Integrable b := by
    rw [integrable_indicator_iff mJ]
    exact cb.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have eq (v) : A τ h v = 𝓕 b (-v) := by
    have j (u v s) : ph (u - v) τ s = ph 0 τ s * cexp (↑(-2 * π * (u * s)) * I) *
        cexp (↑(-2 * π * (s * -v)) * I) := by
      rw [ph, ph, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have int : Integrable (Function.uncurry fun u s : ℝ => (χ s : ℂ) * ph (u - v) τ s * h u)
        (volume.prod (volume.restrict J)) := by
      have a : Integrable (fun z : ℝ × ℝ => h z.1 * (1 : ℂ)) (volume.prod (volume.restrict J)) :=
        h1.mul_prod (integrable_const (1 : ℂ))
      refine (a.bdd_mul (c := 1) (f := fun z : ℝ × ℝ => (χ z.2 : ℂ) * ph (z.1 - v) τ z.2) ?_
        (.of_forall fun z => ?_)).congr (.of_forall fun z => ?_)
      · have := χ_cont
        have c : Continuous fun z : ℝ × ℝ => ph (z.1 - v) τ z.2 := by
          have := ψ_cont
          unfold ph; fun_prop
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · rw [norm_mul, ph_norm, mul_one, norm_real, Real.norm_of_nonneg (χ_mem _).1]
        exact (χ_mem _).2
      · simp [Function.uncurry]
    calc A τ h v = ∫ u, ∫ s in J, (χ s : ℂ) * ph (u - v) τ s * h u := by
          simp only [A, k, intervalIntegral.integral_of_le (show (-(4 / 5) : ℝ) ≤ 4 / 5 by norm_num)]
          congr 1; ext u
          exact (integral_mul_const _ _).symm
      _ = ∫ s in J, ∫ u, (χ s : ℂ) * ph (u - v) τ s * h u := integral_integral_swap int
      _ = ∫ s in J, cexp (↑(-2 * π * (s * -v)) * I) * ((χ s : ℂ) * ph 0 τ s * 𝓕 h s) := by
          congr 1; ext s
          rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, ← integral_const_mul]
          congr 1; ext u
          rw [j, smul_eq_mul]
          have : (-2 * π * u * s) = -2 * π * (u * s) := by ring
          rw [this]; ring
      _ = 𝓕 b (-v) := by
          rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator mJ]
          congr 1; ext s
          by_cases hs : s ∈ J
          · simp only [indicator_of_mem hs, b, smul_eq_mul]
            congr 3; ring_nf
          · simp [hs, b]
  calc eLpNorm (A τ h) 2 volume = eLpNorm (𝓕 b ∘ Neg.neg) 2 volume := by
        congr 1; ext v; exact eq v
    _ = eLpNorm (𝓕 b) 2 volume := eLpNorm_comp_measurePreserving
        (fcont b1).aestronglyMeasurable (Measure.measurePreserving_neg volume)
    _ = eLpNorm b 2 volume := planch b1 b2
    _ ≤ eLpNorm (𝓕 h) 2 volume := eLpNorm_mono mb bb
    _ = _ := F2

/-- Step 3: `‖A_τ h‖₆ ≤ C |τ|^(-1/3) ‖h‖_(6/5)`. -/
theorem slice : ∃ C : ℝ≥0, ∀ τ : ℝ, τ ≠ 0 → ∀ h : ℝ → ℂ, Integrable h →
    eLpNorm (A τ h) 6 volume ≤ C * ENNReal.ofReal (|τ| ^ (-(1 / 3) : ℝ)) *
      eLpNorm h (ENNReal.ofReal (6 / 5)) volume := by
  refine ⟨2 * Real.toNNReal ((16 / √(2 * π)) ^ (2 / 3 : ℝ)), fun τ hτ h hh => ?_⟩
  have τ0 := abs_pos.2 hτ
  let M : ℝ≥0 := Real.toNNReal (16 / √(2 * π * |τ|))
  have M0 : 0 ≤ 16 / √(2 * π * |τ|) := by positivity
  have top (f : ℝ → ℂ) (_ : Measurable f) (_ : ∃ c, ∀ x, ‖f x‖ ≤ c) (hf : Integrable f) :
      eLpNorm (op (fun u v => k (u - v) τ) volume f) ⊤ volume ≤ M * eLpNorm f 1 volume := by
    rw [eLpNorm_exponent_top (op_meas (k_meas τ) ‹_›).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    refine essSup_le_of_ae_le _ (.of_forall fun v => ?_)
    simp only [op]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun u => ?_
    rw [eNorm_mul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (k_decay _ hτ)
  have two (f : ℝ → ℂ) (mf : Measurable f) (hc : ∃ c, ∀ x, ‖f x‖ ≤ c) (hf : Integrable f) :
      eLpNorm (op (fun u v => k (u - v) τ) volume f) 2 volume ≤ (1 : ℝ≥0) * eLpNorm f 2 volume := by
    obtain ⟨c, hc⟩ := hc
    rw [ENNReal.coe_one, one_mul]
    refine A_two τ hf ((memLp_two_iff_integrable_sq_norm mf.aestronglyMeasurable).2 ?_)
    refine (hf.norm.bdd_mul (c := c) mf.norm.aestronglyMeasurable (.of_forall fun x => by
      simpa using hc x)).congr (.of_forall fun x => (sq _).symm)
  have r (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b) := (ENNReal.ofReal_mul ha).symm
  have inv {a : ℝ} (ha : 0 < a) : (ENNReal.ofReal a)⁻¹ = ENNReal.ofReal a⁻¹ :=
    (ENNReal.ofReal_inv_of_pos ha).symm
  have two' : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have six' : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by simp
  have := interp (q := 6) (p := ENNReal.ofReal (6 / 5)) (θ := 1 / 3) (k_meas τ)
    (fun u v => k_bdd (u - v) τ) (by simp) (by norm_num) (by constructor <;> norm_num)
    (by
      rw [two', inv (by norm_num), inv (by norm_num), inv_one, mul_one, r _ _ (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
    (by
      rw [two', six', inv (by norm_num), inv (by norm_num), ENNReal.inv_top, mul_zero, zero_add,
        r _ _ (by norm_num) (by norm_num)]
      norm_num) top two hh
  rw [← A_op] at this
  refine this.trans_eq ?_
  rw [← mul_assoc]
  congr 1
  have e : (M : ℝ) ^ (1 - 1 / 3 : ℝ) = (16 / √(2 * π)) ^ (2 / 3 : ℝ) * |τ| ^ (-(1 / 3) : ℝ) := by
    rw [Real.coe_toNNReal _ M0, Real.sqrt_mul (by positivity), ← div_div,
      div_eq_mul_inv _ √|τ|, Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow |τ|,
      ← Real.rpow_neg τ0.le, ← Real.rpow_mul τ0.le]
    norm_num
  have e' : M ^ (1 - 1 / 3 : ℝ) * (1 : ℝ≥0) ^ (1 / 3 : ℝ) =
      Real.toNNReal ((16 / √(2 * π)) ^ (2 / 3 : ℝ)) * Real.toNNReal (|τ| ^ (-(1 / 3) : ℝ)) := by
    rw [← Real.toNNReal_mul (by positivity), ← e]
    rw [← NNReal.coe_rpow, Real.toNNReal_coe, NNReal.one_rpow, mul_one]
  rw [e', ENNReal.ofReal]
  push_cast
  ring

end
end Arche.Lessons.Multipliers.Slices

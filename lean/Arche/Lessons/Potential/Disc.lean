import Arche.Lessons.Potential.Capacity

/-!
# The capacity of a disc and of a circle

`unif r` is the image of the uniform measure on `(0, 2π]` under `φ ↦ r e^{iφ}`. It is shown to be
the only probability measure on the circle that is not changed by rotations.
-/

open MeasureTheory Set Filter Real Metric
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Arche.Lessons.Potential.Disc
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity

variable {r : ℝ} {z : ℂ}

/-- The point `e^{iφ}`. -/
def ex (φ : ℝ) : ℂ := Complex.exp (Complex.I * φ)

lemma exNorm (φ : ℝ) : ‖ex φ‖ = 1 := by rw [ex, mul_comm]; exact Complex.norm_exp_ofReal_mul_I φ

lemma exCont : Continuous ex := by unfold ex; fun_prop

lemma exAdd (a b : ℝ) : ex (a + b) = ex a * ex b := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma exPeriod (φ : ℝ) : ex (φ + 2 * π) = ex φ := by
  have : ex (2 * π) = 1 := by
    unfold ex; push_cast; rw [mul_comm]; exact Complex.exp_two_pi_mul_I
  rw [exAdd, this, mul_one]

lemma exCircle (φ : ℝ) : circleMap 0 r φ = r * ex φ := by simp [circleMap, ex, mul_comm]

lemma exConj (φ : ℝ) : conj (ex φ) * ex φ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, exNorm]; simp

/-- The points `φ` with `r e^{iφ} = x` form a null set. -/
lemma hitNull (pr : 0 < r) (x : ℂ) : ∀ᵐ φ : ℝ, (r : ℂ) * ex φ ≠ x := by
  have := ((countable_singleton x).preimage_circleMap 0 pr.ne').measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with φ h e
  exact h (by rw [mem_preimage, exCircle, e]; rfl)

/-! ### Step 1 -/

/-- `|z - r e^{iφ}| = |r - z̄ e^{iφ}|`. -/
lemma turn (r : ℝ) (z : ℂ) (φ : ℝ) : ‖z - r * ex φ‖ = ‖(r : ℂ) - conj z * ex φ‖ := by
  have : (r : ℂ) - conj z * ex φ = -conj (z - r * ex φ) * ex φ := by
    rw [map_sub, map_mul, Complex.conj_ofReal]
    linear_combination -(r : ℂ) * exConj φ
  rw [this, norm_mul, norm_neg, exNorm, mul_one, Complex.norm_conj]

/-- The mean value property for the harmonic function `w ↦ ln |r - z̄ w|`. -/
lemma inside (hz : ‖z‖ < r) :
    ∫ φ in (0 : ℝ)..2 * π, Real.log ‖z - r * ex φ‖ = 2 * π * Real.log r := by
  have pr : 0 < r := (norm_nonneg z).trans_lt hz
  have harm : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => Real.log ‖(r : ℂ) - conj z * w‖)
      (closedBall 0 |1|) := by
    intro w hw
    refine AnalyticAt.harmonicAt_log_norm (f := fun w : ℂ => (r : ℂ) - conj z * w)
      (by fun_prop) fun e => ?_
    have l : ‖w‖ ≤ 1 := by simpa using hw
    have : r = ‖z‖ * ‖w‖ := by
      have := congrArg norm (sub_eq_zero.mp e)
      rwa [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg pr.le] at this
    nlinarith [norm_nonneg z]
  have m := harm.circleAverage_eq
  rw [circleAverage_def] at m
  simp only [exCircle, Complex.ofReal_one, one_mul, ← turn, mul_zero, sub_zero, smul_eq_mul,
    Complex.norm_real, Real.norm_of_nonneg pr.le] at m
  rw [← m]
  field_simp

/-! ### Step 2 -/

/-- `|1 - e^{iφ}| = 2 |sin (φ/2)|` is at least `2/π` times the distance of `φ` from `{0, 2π}`. -/
lemma chord {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 2 * π) :
    2 / π * min φ (2 * π - φ) ≤ ‖1 - ex φ‖ := by
  rw [norm_sub_rev, ex, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rcases le_total φ π with h | h
  · have := Real.mul_le_sin (x := φ / 2) (by linarith) (by linarith)
    have c : 2 / π * min φ (2 * π - φ) ≤ 2 / π * φ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    linarith
  · have := Real.mul_le_sin (x := π - φ / 2) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at this
    have c : 2 / π * min φ (2 * π - φ) ≤ 2 / π * (2 * π - φ) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have : 2 / π * (2 * π - φ) = 2 * (2 / π * (π - φ / 2)) := by ring
    linarith

lemma logMeas (z : ℂ) (r : ℝ) : Measurable fun φ : ℝ => Real.log ‖z - r * ex φ‖ :=
  Real.measurable_log.comp (by have := exCont; fun_prop)

/-- `ln |1 - e^{iφ}|` is integrable. -/
lemma oneIntegrable : IntervalIntegrable (fun φ => Real.log ‖1 - ex φ‖) volume 0 (2 * π) := by
  have i1 : IntervalIntegrable (fun φ => |Real.log φ|) volume 0 (2 * π) :=
    intervalIntegral.intervalIntegrable_log'.abs
  have i2 : IntervalIntegrable (fun φ => |Real.log (2 * π - φ)|) volume 0 (2 * π) := by
    have := (intervalIntegral.intervalIntegrable_log' (a := 2 * π) (b := 0)).comp_sub_left (2 * π)
    simpa using this.abs
  have ib := ((i1.add i2).add (intervalIntegrable_const (c := Real.log 2 + |Real.log (2 / π)|)))
  refine ib.mono_fun ?_ ?_
  · have := logMeas 1 1
    simp only [Complex.ofReal_one, one_mul] at this
    exact this.aestronglyMeasurable
  · have pp : (0 : ℝ) ≤ 2 * π := by positivity
    rw [uIoc_of_le pp]
    have off : ∀ᵐ φ : ℝ, φ ≠ 2 * π := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae off] with φ h ne
    have p1 : 0 < φ := h.1
    have p2 : 0 < 2 * π - φ := sub_pos.mpr (lt_of_le_of_ne h.2 ne)
    have low := chord p1.le h.2
    have pm : 0 < min φ (2 * π - φ) := lt_min p1 p2
    have pos : 0 < ‖1 - ex φ‖ := (by positivity : 0 < 2 / π * min φ (2 * π - φ)).trans_le low
    have up : ‖1 - ex φ‖ ≤ 2 := by
      have := norm_sub_le 1 (ex φ)
      rw [exNorm, norm_one] at this
      linarith
    have a := Real.log_le_log pos up
    have b := Real.log_le_log (by positivity) low
    rw [Real.log_mul (by positivity) pm.ne'] at b
    have c : -(|Real.log φ| + |Real.log (2 * π - φ)|) ≤ Real.log (min φ (2 * π - φ)) := by
      rcases min_choice φ (2 * π - φ) with e | e <;> rw [e]
      · linarith [neg_abs_le (Real.log φ), abs_nonneg (Real.log (2 * π - φ))]
      · linarith [neg_abs_le (Real.log (2 * π - φ)), abs_nonneg (Real.log φ)]
    have l2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
    constructor <;> linarith [neg_abs_le (Real.log (2 / π)), abs_nonneg (Real.log (2 / π)),
      abs_nonneg (Real.log φ), abs_nonneg (Real.log (2 * π - φ))]

/-- `∫ ln |1 - e^{iφ}| dφ = 0`, by dominated convergence for `s → 1`. -/
lemma oneInt : ∫ φ in (0 : ℝ)..2 * π, Real.log ‖1 - ex φ‖ = 0 := by
  let s := fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)
  have s0 (k : ℕ) : 0 < s k ∧ s k < 1 := by
    have : (0 : ℝ) < k + 2 := by positivity
    refine ⟨sub_pos.mpr ((div_lt_one this).mpr ?_), sub_lt_self _ (by positivity)⟩
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have ls : Tendsto s atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using this.const_sub 1
  have zero (k : ℕ) : ∫ φ in (0 : ℝ)..2 * π, Real.log ‖1 - s k * ex φ‖ = 0 := by
    have h := inside (r := 1) (z := (s k : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg (s0 k).1.le]; exact (s0 k).2)
    simp only [turn 1 (s k : ℂ)] at h
    simp only [Complex.conj_ofReal, Complex.ofReal_one, Real.log_one, mul_zero] at h
    exact h
  have dist (k : ℕ) (φ : ℝ) : 1 - s k ≤ ‖1 - s k * ex φ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (s k * ex φ)
    rwa [norm_mul, exNorm, norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (s0 k).1.le] at this
  have lim : Tendsto (fun k => ∫ φ in (0 : ℝ)..2 * π, Real.log ‖1 - s k * ex φ‖) atTop
      (𝓝 (∫ φ in (0 : ℝ)..2 * π, Real.log ‖1 - ex φ‖)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun φ => Real.log 2 + |Real.log ‖1 - ex φ‖|)
      (Eventually.of_forall fun k => (logMeas 1 (s k)).aestronglyMeasurable)
      (Eventually.of_forall fun k => ?_) (intervalIntegrable_const.add oneIntegrable.abs) ?_
    · filter_upwards [hitNull one_pos 1] with φ ne _
      have pb : 0 < ‖1 - ex φ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ne (by simp [← e]))
      have h1 : ‖1 - ex φ‖ ≤ 2 * ‖1 - s k * ex φ‖ := by
        have e : 1 - ex φ = (1 - s k * ex φ) - ((1 - s k : ℝ) : ℂ) * ex φ := by push_cast; ring
        have := norm_sub_le (1 - s k * ex φ) (((1 - s k : ℝ) : ℂ) * ex φ)
        rw [← e, norm_mul, exNorm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (sub_pos.mpr (s0 k).2).le] at this
        linarith [dist k φ]
      have h2 : ‖1 - s k * ex φ‖ ≤ 2 := by
        have := norm_sub_le (1 : ℂ) (s k * ex φ)
        rw [norm_mul, exNorm, norm_one, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (s0 k).1.le] at this
        linarith [(s0 k).2]
      have pa : 0 < ‖1 - s k * ex φ‖ := by linarith
      have a := Real.log_le_log pa h2
      have b := Real.log_le_log pb h1
      rw [Real.log_mul two_ne_zero pa.ne'] at b
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le (Real.log ‖1 - ex φ‖), abs_nonneg (Real.log ‖1 - ex φ‖)]
    · filter_upwards [hitNull one_pos 1] with φ ne _
      have pb : ‖1 - ex φ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => ne (by simp [← e]))
      have c : Tendsto (fun k => ‖1 - (s k : ℂ) * ex φ‖) atTop (𝓝 ‖1 - ((1 : ℝ) : ℂ) * ex φ‖) :=
        (((Complex.continuous_ofReal.tendsto _).comp ls).mul_const _).const_sub _ |>.norm
      rw [Complex.ofReal_one, one_mul] at c
      exact c.log pb
  exact tendsto_nhds_unique (lim.congr zero) tendsto_const_nhds |>.symm ▸ rfl

/-- The function under the integral in (a), for points of the closed disc: integrability and the
value of the integral. On the circle a rotation and a scaling lead to `z = r = 1`. -/
lemma potential (pr : 0 < r) (hz : ‖z‖ ≤ r) :
    IntervalIntegrable (fun φ => Real.log ‖z - r * ex φ‖) volume 0 (2 * π) ∧
      ∫ φ in (0 : ℝ)..2 * π, Real.log ‖z - r * ex φ‖ = 2 * π * Real.log r := by
  rcases lt_or_eq_of_le hz with h | h
  · refine ⟨Continuous.intervalIntegrable ?_ _ _, inside h⟩
    have := exCont
    refine Continuous.log (by fun_prop) fun φ e => ?_
    have e' := sub_eq_zero.mp (norm_eq_zero.mp e)
    rw [e', norm_mul, exNorm, mul_one, Complex.norm_real, Real.norm_of_nonneg pr.le] at h
    exact lt_irrefl _ h
  · obtain ⟨α, hα⟩ : ∃ α : ℝ, z = r * ex α := by
      refine ⟨z.arg, ?_⟩
      rw [← h, ex, mul_comm Complex.I]
      exact (Complex.norm_mul_exp_arg_mul_I z).symm
    let f := fun φ => Real.log ‖1 - ex φ‖
    have per : Function.Periodic f (2 * π) := fun φ => by simp only [f, exPeriod]
    have eq : ∀ᵐ φ : ℝ, Real.log r + f (φ - α) = Real.log ‖z - r * ex φ‖ := by
      filter_upwards [hitNull pr z] with φ ne
      have e : z - r * ex φ = r * ex α * (1 - ex (φ - α)) := by
        have : ex φ = ex α * ex (φ - α) := by rw [← exAdd]; congr 1; ring
        rw [hα, this]; ring
      have nz : ‖1 - ex (φ - α)‖ ≠ 0 := by
        intro c
        apply ne
        rw [norm_eq_zero.mp c, mul_zero, sub_eq_zero] at e
        exact e.symm
      rw [e, norm_mul, norm_mul, exNorm, mul_one, Complex.norm_real, Real.norm_of_nonneg pr.le,
        Real.log_mul pr.ne' nz]
    have iF : IntervalIntegrable (fun φ => f (φ - α)) volume 0 (2 * π) := by
      have := (per.intervalIntegrable₀ (by positivity) oneIntegrable (0 - α)
        (2 * π - α)).comp_sub_right α
      simpa using this
    have vF : ∫ φ in (0 : ℝ)..2 * π, f (φ - α) = 0 := by
      rw [intervalIntegral.integral_comp_sub_right f α]
      have := per.intervalIntegral_add_eq (0 - α) 0
      rw [zero_add, show 0 - α + 2 * π = 2 * π - α by ring] at this
      rw [this]
      exact oneInt
    refine ⟨(intervalIntegrable_const.add iF).congr_ae (ae_restrict_of_ae eq), ?_⟩
    rw [← intervalIntegral.integral_congr_ae (eq.mono fun φ h _ => h),
      intervalIntegral.integral_add intervalIntegrable_const iF, vF]
    simp

/-! ### The uniform measure on the circle -/

/-- The image of the uniform measure on `(0, 2π]` under `φ ↦ r e^{iφ}`. -/
def unif (r : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ • (volume.restrict (Ioc 0 (2 * π))).map fun φ : ℝ => (r : ℂ) * ex φ

/-- `σ` is a probability measure on the circle that is not changed by rotations around `0`. -/
def Uniform (r : ℝ) (σ : Measure ℂ) : Prop :=
  IsProbabilityMeasure σ ∧ OnSet {x : ℂ | ‖x‖ = r} σ ∧ ∀ θ : ℝ, σ.map (fun x => ex θ * x) = σ

lemma pMeas (r : ℝ) : Measurable fun φ : ℝ => (r : ℂ) * ex φ := by
  have := exCont
  exact Continuous.measurable (by fun_prop)

instance (r : ℝ) : IsProbabilityMeasure (unif r) := ⟨by
  have p : (0 : ℝ) < 2 * π := by positivity
  rw [unif, smul_apply, Measure.map_apply (pMeas r) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr p).ne' ENNReal.ofReal_ne_top⟩

/-- Integrals against `unif r`. -/
lemma unifInt {f : ℂ → ℝ} (mf : AEStronglyMeasurable f
      ((volume.restrict (Ioc 0 (2 * π))).map fun φ : ℝ => (r : ℂ) * ex φ)) :
    ∫ y, f y ∂(unif r) = (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, f (r * ex φ) := by
  have p : (0 : ℝ) ≤ 2 * π := by positivity
  rw [unif, integral_smul_measure, integral_map (pMeas r).aemeasurable mf,
    intervalIntegral.integral_of_le p, ENNReal.toReal_inv, ENNReal.toReal_ofReal p, smul_eq_mul]

/-- The mean of a continuous function over the circle, started at any of its points. -/
lemma meanAt (f : ℂ → ℝ) {x : ℂ} (hx : ‖x‖ = r) :
    ∫ θ in (0 : ℝ)..2 * π, f (ex θ * x) = ∫ φ in (0 : ℝ)..2 * π, f (r * ex φ) := by
  have e : x = r * ex x.arg := by
    rw [← hx, ex, mul_comm Complex.I]
    exact (Complex.norm_mul_exp_arg_mul_I x).symm
  let F := fun φ => f (r * ex φ)
  have per : Function.Periodic F (2 * π) := fun φ => by simp only [F, exPeriod]
  have h (θ : ℝ) : f (ex θ * x) = F (θ + x.arg) := by
    simp only [F]
    conv_lhs => rw [e]
    rw [exAdd]
    congr 1; ring
  simp only [h]
  rw [intervalIntegral.integral_comp_add_right F, zero_add, add_comm (2 * π)]
  have := per.intervalIntegral_add_eq x.arg 0
  rwa [zero_add] at this

/-- An invariant probability measure on the circle is the image of the uniform measure. -/
lemma eqUnif {σ : Measure ℂ} (h : Uniform r σ) : σ = unif r := by
  obtain ⟨_, on, inv⟩ := h
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have cf : Continuous f := f.continuous
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous cf
  have p : (0 : ℝ) ≤ 2 * π := by positivity
  have ce := exCont
  have rot (θ : ℝ) : ∫ x, f (ex θ * x) ∂σ = ∫ x, f x ∂σ := by
    conv_rhs => rw [← inv θ]
    exact (integral_map (Continuous.measurable (by fun_prop)).aemeasurable
      cf.aestronglyMeasurable).symm
  have ae : ∀ᵐ x ∂σ, ‖x‖ = r := by rw [ae_iff]; exact on
  have int : Integrable (Function.uncurry fun (θ : ℝ) (x : ℂ) => f (ex θ * x))
      ((volume.restrict (Ioc 0 (2 * π))).prod σ) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) M
      (Eventually.of_forall fun q => hM _)
    unfold Function.uncurry
    fun_prop
  have sw := integral_integral_swap int
  simp only [rot, ← intervalIntegral.integral_of_le p] at sw
  rw [integral_congr_ae (ae.mono fun x hx => meanAt f hx)] at sw
  rw [unifInt cf.aestronglyMeasurable]
  simp at sw
  rw [← sw]
  field_simp

lemma unifUniform (pr : 0 < r) : Uniform r (unif r) := by
  refine ⟨inferInstance, ?_, fun θ => ?_⟩
  · have mC : MeasurableSet {x : ℂ | ‖x‖ = r} := measurableSet_eq_fun measurable_norm measurable_const
    unfold OnSet unif
    rw [smul_apply, Measure.map_apply (pMeas r) mC.compl]
    have : (fun φ : ℝ => (r : ℂ) * ex φ) ⁻¹' {x : ℂ | ‖x‖ = r}ᶜ = ∅ := by
      ext φ
      simp [exNorm, abs_of_pos pr]
    rw [this]
    simp
  · refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    have cf : Continuous f := f.continuous
    have cm : Continuous fun x : ℂ => ex θ * x := by fun_prop
    rw [integral_map cm.measurable.aemeasurable cf.aestronglyMeasurable,
      unifInt (f := fun x => f (ex θ * x)) (cf.comp cm).aestronglyMeasurable,
      unifInt cf.aestronglyMeasurable]
    congr 1
    have h (φ : ℝ) : f (ex θ * (r * ex φ)) = f (ex φ * (r * ex θ)) :=
      congrArg f (by ring)
    simp only [h]
    exact meanAt f (by rw [norm_mul, exNorm, mul_one, Complex.norm_real, Real.norm_of_nonneg pr.le])

/-- x.ana.potential.disc.solution, part (a), Steps 1 and 2 together. -/
theorem partA (pr : 0 < r) (hz : ‖z‖ ≤ r) :
    Integrable (fun y => Real.log (1 / ‖z - y‖)) (unif r) ∧
      ∫ y, Real.log (1 / ‖z - y‖) ∂(unif r) = Real.log (1 / r) := by
  obtain ⟨i, v⟩ := potential pr hz
  have p : (0 : ℝ) < 2 * π := by positivity
  have m : Measurable fun y : ℂ => Real.log (1 / ‖z - y‖) := by fun_prop
  have e (φ : ℝ) : Real.log (1 / ‖z - r * ex φ‖) = -Real.log ‖z - r * ex φ‖ := by
    rw [one_div, Real.log_inv]
  constructor
  · refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr p).ne')
    rw [integrable_map_measure m.aestronglyMeasurable (pMeas r).aemeasurable]
    have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le p.le).mp i).neg
    refine this.congr (Eventually.of_forall fun φ => ?_)
    exact (e φ).symm
  · rw [unifInt m.aestronglyMeasurable]
    simp only [e, intervalIntegral.integral_neg, v]
    rw [one_div, Real.log_inv]
    field_simp

/-! ### Step 3 -/

lemma noAtom (pr : 0 < r) (x : ℂ) : ∀ᵐ y ∂(unif r), x ≠ y := by
  have h : ∀ᵐ y ∂((volume.restrict (Ioc 0 (2 * π))).map fun φ : ℝ => (r : ℂ) * ex φ),
      y ∈ ({x} : Set ℂ)ᶜ :=
    (ae_map_iff (pMeas r).aemeasurable (measurableSet_singleton x).compl).mpr
      (ae_restrict_of_ae (hitNull pr x))
  have h' : ∀ᵐ y ∂((volume.restrict (Ioc 0 (2 * π))).map fun φ : ℝ => (r : ℂ) * ex φ), x ≠ y :=
    h.mono fun y hy (e : x = y) => hy e.symm
  exact Measure.ae_smul_measure h' _

/-- `I(μ, σ) = ln (1/r)` for every probability measure `μ` on the closed disc. -/
lemma mixedDisc (pr : 0 < r) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : OnSet {x : ℂ | ‖x‖ ≤ r} μ) : I μ (unif r) = ((Real.log (1 / r) : ℝ) : EReal) := by
  let D := {x : ℂ | ‖x‖ ≤ r}
  have hR : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ 2 * r := fun x hx y hy =>
    (norm_sub_le x y).trans (by linarith [show ‖x‖ ≤ r from hx, show ‖y‖ ≤ r from hy])
  have hσ : OnSet D (unif r) :=
    measure_mono_null (compl_subset_compl.mpr fun x hx => le_of_eq hx) (unifUniform pr).2.1
  have aD : ∀ᵐ y ∂(unif r), y ∈ D := by rw [ae_iff]; exact hσ
  have aμ : ∀ᵐ x ∂μ, x ∈ D := by rw [ae_iff]; exact hμ
  have inner (x : ℂ) (hx : x ∈ D) : ∫⁻ y, L (2 * r) x y ∂(unif r) =
      ENNReal.ofReal (Real.log (2 * r) + Real.log (1 / r)) := by
    obtain ⟨i, v⟩ := partA pr hx
    have a : ∀ᵐ y ∂(unif r), L (2 * r) x y =
        ENNReal.ofReal (Real.log (2 * r) + Real.log (1 / ‖x - y‖)) ∧
        0 ≤ Real.log (2 * r) + Real.log (1 / ‖x - y‖) := by
      filter_upwards [noAtom pr x, aD] with y ne hy
      have pd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
      have e : Real.log (2 * r / ‖x - y‖) = Real.log (2 * r) + Real.log (1 / ‖x - y‖) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; ring
      rw [← e]
      exact ⟨by simp [L, ne], Real.log_nonneg ((one_le_div pd).mpr (hR x hx y hy))⟩
    have i2 : Integrable (fun y => Real.log (2 * r) + Real.log (1 / ‖x - y‖)) (unif r) :=
      (integrable_const _).add i
    rw [lintegral_congr_ae (a.mono fun y h => h.1),
      ← ofReal_integral_eq_lintegral_ofReal i2 (a.mono fun y h => h.2),
      integral_add (integrable_const _) i, v]
    simp
  have j : J (2 * r) μ (unif r) = ENNReal.ofReal (Real.log (2 * r) + Real.log (1 / r)) := by
    rw [J, lintegral_prod _ (LMeas _).aemeasurable, lintegral_congr_ae (aμ.mono inner)]
    simp
  have nn : 0 ≤ Real.log (2 * r) + Real.log (1 / r) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_nonneg ?_
    field_simp
    norm_num
  rw [translate hμ hσ (by positivity) hR, j, EReal.coe_ennreal_ofReal, max_eq_left nn,
    ← EReal.coe_sub]
  congr 1; ring

lemma discCompact (r : ℝ) : IsCompact {x : ℂ | ‖x‖ ≤ r} := by
  have := isCompact_closedBall (0 : ℂ) r
  simpa [closedBall] using this

lemma circleCompact (r : ℝ) : IsCompact {x : ℂ | ‖x‖ = r} := by
  have := isCompact_sphere (0 : ℂ) r
  simpa [sphere] using this

/-- `I(μ) ≥ ln (1/r) = I(σ)` on the disc, with equality only for `μ = σ`. -/
lemma least (pr : 0 < r) (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (hμ : OnSet {x : ℂ | ‖x‖ ≤ r} μ) : ((Real.log (1 / r) : ℝ) : EReal) ≤ I μ μ ∧
      (I μ μ = ((Real.log (1 / r) : ℝ) : EReal) → μ = unif r) := by
  have hσ : OnSet {x : ℂ | ‖x‖ ≤ r} (unif r) :=
    measure_mono_null (compl_subset_compl.mpr fun x hx => le_of_eq hx) (unifUniform pr).2.1
  have eσ := mixedDisc pr (unif r) hσ
  have eμ := mixedDisc pr μ hμ
  by_cases fin : I μ μ = ⊤
  · rw [fin]
    exact ⟨le_top, fun h => absurd h.symm (EReal.coe_ne_top _)⟩
  have ne : ({x : ℂ | ‖x‖ ≤ r}).Nonempty := ⟨0, by simp [pr.le]⟩
  obtain ⟨_, _, h⟩ := energy (discCompact r) ne μ (unif r) hμ hσ
  obtain ⟨_, le, iff⟩ := h fin (by rw [eσ]; exact EReal.coe_ne_top _)
  have bot := notBot (discCompact r) hμ hμ
  rw [eσ, eμ, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul] at le iff
  lift I μ μ to ℝ using ⟨fin, bot⟩ with i
  rw [← EReal.coe_add] at le iff
  rw [EReal.coe_le_coe_iff] at le ⊢
  rw [EReal.coe_eq_coe_iff] at iff ⊢
  exact ⟨by linarith, fun h => iff.mp (by linarith)⟩

/-- Every set between the circle and the disc has the least energy `ln (1/r)`. -/
lemma least_eq (pr : 0 < r) {A : Set ℂ} (lo : {x : ℂ | ‖x‖ = r} ⊆ A) (up : A ⊆ {x : ℂ | ‖x‖ ≤ r}) :
    V A = ((Real.log (1 / r) : ℝ) : EReal) ∧ cap A = r := by
  have hσ : OnSet {x : ℂ | ‖x‖ ≤ r} (unif r) :=
    measure_mono_null (compl_subset_compl.mpr fun x hx => le_of_eq hx) (unifUniform pr).2.1
  have v : V A = ((Real.log (1 / r) : ℝ) : EReal) := by
    refine le_antisymm (sInf_le ⟨unif r, inferInstance,
      measure_mono_null (compl_subset_compl.mpr lo) (unifUniform pr).2.1, mixedDisc pr _ hσ⟩) ?_
    refine le_sInf ?_
    rintro _ ⟨μ, _, h, rfl⟩
    exact (least pr μ (measure_mono_null (compl_subset_compl.mpr up) h)).1
  refine ⟨v, ?_⟩
  rw [cap, v, ← EReal.coe_neg, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le, one_div,
    Real.log_inv, neg_neg, Real.exp_log pr]

/-- `σ` is the equilibrium measure of `A`: the only probability measure on `A` of least energy. -/
def Equilibrium (A : Set ℂ) (σ : Measure ℂ) : Prop :=
  (IsProbabilityMeasure σ ∧ OnSet A σ ∧ I σ σ = V A) ∧
    ∀ μ : Measure ℂ, IsProbabilityMeasure μ → OnSet A μ → I μ μ = V A → μ = σ

lemma equil (pr : 0 < r) {A : Set ℂ} (lo : {x : ℂ | ‖x‖ = r} ⊆ A) (up : A ⊆ {x : ℂ | ‖x‖ ≤ r}) :
    Equilibrium A (unif r) := by
  have hσ : OnSet {x : ℂ | ‖x‖ ≤ r} (unif r) :=
    measure_mono_null (compl_subset_compl.mpr fun x hx => le_of_eq hx) (unifUniform pr).2.1
  have v := (least_eq pr lo up).1
  refine ⟨⟨inferInstance, measure_mono_null (compl_subset_compl.mpr lo) (unifUniform pr).2.1,
    (mixedDisc pr _ hσ).trans v.symm⟩, fun μ _ h e => ?_⟩
  exact (least pr μ (measure_mono_null (compl_subset_compl.mpr up) h)).2 (e.trans v)

/-- x.ana.potential.disc.solution. There is exactly one probability measure `σ` on the circle
that is not changed by rotations. (a) Its potential is `ln (1/r)` at every point of the disc.
(b) Disc and circle have the capacity `r`, and `σ` is the equilibrium measure of both. -/
theorem disc (pr : 0 < r) : (∃! σ : Measure ℂ, Uniform r σ) ∧
    ∀ σ : Measure ℂ, Uniform r σ →
      (∀ x : ℂ, ‖x‖ ≤ r → Integrable (fun y => Real.log (1 / ‖x - y‖)) σ ∧
        ∫ y, Real.log (1 / ‖x - y‖) ∂σ = Real.log (1 / r)) ∧
      cap {x : ℂ | ‖x‖ ≤ r} = r ∧ cap {x : ℂ | ‖x‖ = r} = r ∧
      Equilibrium {x : ℂ | ‖x‖ ≤ r} σ ∧ Equilibrium {x : ℂ | ‖x‖ = r} σ := by
  refine ⟨⟨unif r, unifUniform pr, fun σ h => eqUnif h⟩, fun σ h => ?_⟩
  rw [eqUnif h]
  have sub : {x : ℂ | ‖x‖ = r} ⊆ {x : ℂ | ‖x‖ ≤ r} := fun x hx => le_of_eq hx
  exact ⟨fun x hx => partA pr hx, (least_eq pr sub Subset.rfl).2, (least_eq pr Subset.rfl sub).2,
    equil pr sub Subset.rfl, equil pr Subset.rfl sub⟩

end Arche.Lessons.Potential.Disc

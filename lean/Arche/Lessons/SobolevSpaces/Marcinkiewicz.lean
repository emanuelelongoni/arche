import Arche.Lessons.LebesgueMeasure.Maximal

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal
noncomputable section
namespace Arche.Lessons.SobolevSpaces.Marcinkiewicz

variable {α β Y : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Y]
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-! ### Step 1: integrals over levels, and the two parts of a function -/

omit [SigmaFinite μ] in
/-- Fubini's theorem for a kernel that depends on a level and on the value of a function. -/
lemma swap [SigmaFinite μ] {K : ℝ → Y → ℝ≥0∞} (hK : Measurable (Function.uncurry K)) {u : α → Y}
    (hu : AEMeasurable u μ) (s : Set ℝ) :
    ∫⁻ t in s, ∫⁻ x, K t (u x) ∂μ = ∫⁻ x, (∫⁻ t in s, K t (u x)) ∂μ := by
  have l (t : ℝ) : ∫⁻ x, K t (u x) ∂μ = ∫⁻ x, K t (hu.mk u x) ∂μ :=
    lintegral_congr_ae (hu.ae_eq_mk.mono fun x hx => by simp only [hx])
  have r : ∫⁻ x, (∫⁻ t in s, K t (u x)) ∂μ = ∫⁻ x, (∫⁻ t in s, K t (hu.mk u x)) ∂μ :=
    lintegral_congr_ae (hu.ae_eq_mk.mono fun x hx => by simp only [hx])
  simp only [l, r]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact hK.comp (measurable_fst.prodMk (hu.measurable_mk.comp measurable_snd))

/-- The integral of a power up to a level. -/
lemma below {q y : ℝ} (hq : -1 < q) (hy : 0 ≤ y) :
    ∫⁻ t in Ioo 0 y, ENNReal.ofReal (t ^ q) = ENNReal.ofReal (y ^ (q + 1) / (q + 1)) := by
  have i : IntegrableOn (fun t : ℝ => t ^ q) (Ioc 0 y) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hy]
    exact intervalIntegral.intervalIntegrable_rpow' hq
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal i
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hy, integral_rpow (.inl hq), Real.zero_rpow (by linarith), sub_zero]

/-- The integral of a power beyond a level. -/
lemma beyond {q y : ℝ} (hq : q < -1) (hy : 0 < y) :
    ∫⁻ t in Ioi y, ENNReal.ofReal (t ^ q) = ENNReal.ofReal (y ^ (q + 1) / (-(q + 1))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hq hy)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (hy.trans ht).le _),
    integral_Ioi_rpow_of_lt hq hy, div_neg, neg_div]

/-- Step 1: the integral of a power is an integral over the levels. -/
lemma levels {p : ℝ} (hp : 0 < p) {h : β → ℝ≥0∞} (hh : AEMeasurable h ν) :
    ∫⁻ x, h x ^ p ∂ν =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * ν {x | ENNReal.ofReal t < h x} := by
  let K : ℝ → ℝ≥0∞ → ℝ≥0∞ := fun t y =>
    ENNReal.ofReal (p * t ^ (p - 1)) * {z : ℝ × ℝ≥0∞ | ENNReal.ofReal z.1 < z.2}.indicator 1 (t, y)
  have hK : Measurable (Function.uncurry K) := by
    refine Measurable.mul (by fun_prop) ?_
    exact measurable_one.indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) measurable_snd)
  have inner (y : ℝ≥0∞) : ∫⁻ t in Ioi (0:ℝ), K t y = y ^ p := by
    have low {z : ℝ} (hz : 0 ≤ z) (hy : ENNReal.ofReal z ≤ y) :
        ENNReal.ofReal (z ^ p) ≤ ∫⁻ t in Ioi (0:ℝ), K t y := by
      calc ENNReal.ofReal (z ^ p) = ∫⁻ t in Ioo 0 z, ENNReal.ofReal (p * t ^ (p - 1)) := by
            simp only [ENNReal.ofReal_mul hp.le]
            rw [lintegral_const_mul _ (by fun_prop), below (by linarith) hz,
              ← ENNReal.ofReal_mul hp.le]
            congr 1; rw [sub_add_cancel]; field_simp
        _ = ∫⁻ t in Ioo 0 z, K t y := setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
            have : ENNReal.ofReal t < y :=
              ((ENNReal.ofReal_lt_ofReal_iff (ht.1.trans ht.2)).mpr ht.2).trans_le hy
            simp [K, this]
        _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self
    rcases eq_or_ne y ∞ with rfl | hy
    · rw [ENNReal.top_rpow_of_pos hp, eq_top_iff]
      have lim : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ p)) atTop (𝓝 ∞) := (ENNReal.tendsto_ofReal_atTop.comp
        ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop))
      exact le_of_tendsto' lim fun n => low (Nat.cast_nonneg n) le_top
    · refine le_antisymm ?_ (by
        have := low ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hy).le
        rwa [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
          ENNReal.ofReal_toReal hy] at this)
      calc _ ≤ ∫⁻ t in Ioi (0:ℝ), (Ioo 0 y.toReal).indicator
              (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t :=
            setLIntegral_mono' measurableSet_Ioi fun t ht => by
              by_cases h : ENNReal.ofReal t < y
              · have : t ∈ Ioo 0 y.toReal := ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hy).mp h⟩
                simp [K, h, this]
              · simp [K, h]
        _ ≤ ∫⁻ t in Ioo 0 y.toReal, ENNReal.ofReal (p * t ^ (p - 1)) := by
            rw [← lintegral_indicator measurableSet_Ioo]; exact setLIntegral_le_lintegral _ _
        _ = _ := by
            simp only [ENNReal.ofReal_mul hp.le]
            rw [lintegral_const_mul _ (by fun_prop), below (by linarith) ENNReal.toReal_nonneg,
              ← ENNReal.ofReal_mul hp.le, sub_add_cancel, mul_div_cancel₀ _ hp.ne',
              ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hy]
  simp only [← inner]
  rw [← swap hK hh]
  refine lintegral_congr fun t => ?_
  simp only [K]
  have e : (fun x => {z : ℝ × ℝ≥0∞ | ENNReal.ofReal z.1 < z.2}.indicator (1 : ℝ × ℝ≥0∞ → ℝ≥0∞) (t, h x)) =
    {x | ENNReal.ofReal t < h x}.indicator 1 := by
    ext x; simp [indicator]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e,
    lintegral_indicator_one₀ (nullMeasurableSet_lt aemeasurable_const hh)]

/-- `f^t`: the function where its absolute value is greater than `s`. -/
def large (f : α → E) (s : ℝ) : α → E := {x | s < ‖f x‖}.indicator f

/-- `f_t`: the function where its absolute value is at most `s`. -/
def small (f : α → E) (s : ℝ) : α → E := {x | ‖f x‖ ≤ s}.indicator f

omit [MeasurableSpace α] in
lemma large_add_small (f : α → E) (s : ℝ) : large f s + small f s = f := by
  ext x
  by_cases h : s < ‖f x‖
  · simp [large, small, h, not_le.mpr h]
  · simp [large, small, h, not_lt.mp h]

omit [SigmaFinite μ] in
lemma large_meas {f : α → E} (hf : AEStronglyMeasurable f μ) (s : ℝ) :
    AEStronglyMeasurable (large f s) μ :=
  hf.indicator₀ (nullMeasurableSet_lt aemeasurable_const hf.norm.aemeasurable)

omit [SigmaFinite μ] in
lemma small_meas {f : α → E} (hf : AEStronglyMeasurable f μ) (s : ℝ) :
    AEStronglyMeasurable (small f s) μ :=
  hf.indicator₀ (nullMeasurableSet_le hf.norm.aemeasurable aemeasurable_const)

omit [SigmaFinite μ] in
/-- Step 1: the large part is integrable. -/
lemma large_mem {f : α → E} {p : ℝ} (hp : 1 < p) (hf : MemLp f (.ofReal p) μ) {s : ℝ} (hs : 0 < s) :
    MemLp (large f s) 1 μ := by
  have hp0 : 0 < p := by linarith
  rw [memLp_one_iff_integrable]
  have i : Integrable (fun x => ‖f x‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using hf.integrable_norm_rpow (by simpa) (by simp)
  refine (i.const_mul (s ^ (1 - p))).mono' (large_meas hf.aestronglyMeasurable s) (.of_forall fun x => ?_)
  by_cases h : s < ‖f x‖
  · have hx : 0 < ‖f x‖ := hs.trans h
    calc ‖large f s x‖ = ‖f x‖ ^ (1 - p) * ‖f x‖ ^ p := by
          rw [← Real.rpow_add hx]; simp [large, h]
      _ ≤ _ := by
          gcongr ?_ * _
          exact Real.rpow_le_rpow_of_nonpos hs h.le (by linarith)
  · simp only [large, mem_ofPred_eq, h, not_false_eq_true, indicator_of_notMem, norm_zero]
    positivity

omit [SigmaFinite μ] in
/-- Step 1: the small part has an integrable power with the exponent `r`. -/
lemma small_mem {f : α → E} {p : ℝ} (hp : 1 < p) (hf : MemLp f (.ofReal p) μ) {s : ℝ} (hs : 0 < s)
    {r : ℝ≥0∞} (hr : ENNReal.ofReal p < r) : MemLp (small f s) r μ := by
  have hp0 : 0 < p := by linarith
  have bd (x) : ‖small f s x‖ ≤ s := by
    by_cases h : ‖f x‖ ≤ s <;> simp [small, h, hs.le]
  rcases eq_or_ne r ∞ with rfl | hr'
  · exact memLp_top_of_bound (small_meas hf.aestronglyMeasurable s) s (.of_forall bd)
  have r0 : r ≠ 0 := (zero_le.trans_lt hr).ne'
  have pr : p < r.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hp0.le hr').mp hr
  rw [← integrable_norm_rpow_iff (small_meas hf.aestronglyMeasurable s) r0 hr']
  have i : Integrable (fun x => ‖f x‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using hf.integrable_norm_rpow (by simpa) (by simp)
  refine (i.const_mul (s ^ (r.toReal - p))).mono'
    ((small_meas hf.aestronglyMeasurable s).norm.aemeasurable.pow_const _).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases h : ‖f x‖ ≤ s
  · rcases (norm_nonneg (f x)).eq_or_lt with h0 | h0
    · have : small f s x = f x := by simp [small, h]
      rw [this, ← h0, Real.zero_rpow (by linarith), Real.zero_rpow hp0.ne', mul_zero]
    calc ‖small f s x‖ ^ r.toReal = ‖f x‖ ^ (r.toReal - p) * ‖f x‖ ^ p := by
          rw [← Real.rpow_add h0]; simp [small, h]
      _ ≤ _ := by gcongr ?_ * _; exact Real.rpow_le_rpow h0.le h (by linarith)
  · simp only [small, mem_ofPred_eq, h, not_false_eq_true, indicator_of_notMem, norm_zero]
    rw [Real.zero_rpow (by linarith)]; positivity

/-- `f` lies in `L^1 + L^r`. -/
def InSum (μ : Measure α) (r : ℝ≥0∞) (f : α → E) : Prop :=
  ∃ g h, MemLp g 1 μ ∧ MemLp h r μ ∧ f = g + h

omit [SigmaFinite μ] [SigmaFinite ν] in
/-- Step 1: the level sets of the image are controlled by those of the two parts. -/
lemma split {S : (α → E) → β → ℝ≥0∞} {r : ℝ≥0∞}
    (hsub : ∀ f g, InSum μ r f → InSum μ r g → ∀ᵐ x ∂ν, S (f + g) x ≤ S f x + S g x)
    {f : α → E} {p : ℝ} (hp : 1 < p) (hf : MemLp f (.ofReal p) μ) (hr : ENNReal.ofReal p < r)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ν {x | ENNReal.ofReal t < S f x} ≤ ν {x | ENNReal.ofReal (t / 2) < S (large f s) x} +
      ν {x | ENNReal.ofReal (t / 2) < S (small f s) x} := by
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hsub _ _ ⟨_, 0, large_mem hp hf hs, .zero, (add_zero _).symm⟩
    ⟨0, _, .zero, small_mem hp hf hs hr, (zero_add _).symm⟩] with x hx h
  rw [large_add_small] at hx
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
  refine (h.trans_le (hx.trans (add_le_add hc.1 hc.2))).ne ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ### Steps 2 and 3: the two integrals -/

/-- The term of the large part, after the integrals are exchanged. -/
lemma first_term {f : α → E} (hf : AEStronglyMeasurable f μ) {p A a : ℝ} (hp : 1 < p) (hA : 0 ≤ A)
    (ha : 0 < a) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      (ENNReal.ofReal (A / (t / 2)) * ∫⁻ x, ‖large f (a * t) x‖ₑ ∂μ) =
    ENNReal.ofReal (2 * A * p / (p - 1) * a ^ (1 - p)) * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun t y => ENNReal.ofReal (p * t ^ (p - 1)) *
    (ENNReal.ofReal (A / (t / 2)) * {z : ℝ × ℝ | a * z.1 < z.2}.indicator (fun z => .ofReal z.2) (t, y))
  have hK : Measurable (Function.uncurry K) := by
    refine Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) ?_)
    exact Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))
  have e (t : ℝ) : ENNReal.ofReal (p * t ^ (p - 1)) *
      (ENNReal.ofReal (A / (t / 2)) * ∫⁻ x, ‖large f (a * t) x‖ₑ ∂μ) = ∫⁻ x, K t ‖f x‖ ∂μ := by
    simp only [K]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 2
    refine lintegral_congr fun x => ?_
    by_cases h : a * t < ‖f x‖ <;> simp [large, h]
  simp only [e]
  rw [swap hK hf.norm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have hy := norm_nonneg (f x)
  generalize ‖f x‖ = y at hy
  calc ∫⁻ t in Ioi (0:ℝ), K t y = ∫⁻ t in Ioi (0:ℝ), (Ioo 0 (y / a)).indicator
        (fun t => ENNReal.ofReal (2 * A * p * y) * ENNReal.ofReal (t ^ (p - 2))) t := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht : 0 < t := ht
        by_cases h : a * t < y
        · have : t ∈ Ioo 0 (y / a) := ⟨ht, by rwa [lt_div_iff₀ ha, mul_comm]⟩
          simp only [K, mem_ofPred_eq, h, indicator_of_mem, this]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one ht.ne']
          field_simp
        · have : t ∉ Ioo 0 (y / a) := fun k => h (by rw [mul_comm]; exact (lt_div_iff₀ ha).mp k.2)
          simp [K, h, this]
    _ = ENNReal.ofReal (2 * A * p * y) * ∫⁻ t in Ioo 0 (y / a), ENNReal.ofReal (t ^ (p - 2)) := by
        rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by
        rw [below (by linarith) (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity))]
        congr 1
        rw [show p - 2 + 1 = p - 1 by ring, Real.div_rpow hy ha.le, show 1 - p = -(p - 1) by ring,
          Real.rpow_neg ha.le]
        rcases hy.eq_or_lt with rfl | hy
        · rw [Real.zero_rpow (by linarith : p ≠ 0)]; simp
        have := Real.rpow_sub_one hy.ne' p
        rw [this]; field_simp

/-- The term of the small part, after the integrals are exchanged. -/
lemma second_term {f : α → E} (hf : AEStronglyMeasurable f μ) {p r B : ℝ} (hp : 1 < p) (hr : p < r)
    (hB : 0 ≤ B) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      (ENNReal.ofReal ((B / (t / 2)) ^ r) * ∫⁻ x, ENNReal.ofReal (‖small f (1 * t) x‖ ^ r) ∂μ) =
    ENNReal.ofReal ((2 * B) ^ r * p / (r - p)) * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ := by
  have hr0 : 0 < r := by linarith
  let K : ℝ → ℝ → ℝ≥0∞ := fun t y => ENNReal.ofReal (p * t ^ (p - 1)) *
    (ENNReal.ofReal ((B / (t / 2)) ^ r) *
      {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => .ofReal (z.2 ^ r)) (t, y))
  have hK : Measurable (Function.uncurry K) := by
    refine Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) ?_)
    exact Measurable.indicator (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))
  have e (t : ℝ) : ENNReal.ofReal (p * t ^ (p - 1)) * (ENNReal.ofReal ((B / (t / 2)) ^ r) *
      ∫⁻ x, ENNReal.ofReal (‖small f (1 * t) x‖ ^ r) ∂μ) = ∫⁻ x, K t ‖f x‖ ∂μ := by
    simp only [K]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 2
    refine lintegral_congr fun x => ?_
    by_cases h : ‖f x‖ ≤ t <;> simp [small, h, Real.zero_rpow hr0.ne']
  simp only [e]
  rw [swap hK hf.norm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  have hy := norm_nonneg (f x)
  generalize ‖f x‖ = y at hy
  rcases hy.eq_or_lt with rfl | hy
  · rw [Real.zero_rpow (by linarith : p ≠ 0)]
    simp [K, indicator, Real.zero_rpow hr0.ne']
  calc ∫⁻ t in Ioi (0:ℝ), K t y = ∫⁻ t in Ioi (0:ℝ), (Ici y).indicator
        (fun t => ENNReal.ofReal ((2 * B) ^ r * p * y ^ r) * ENNReal.ofReal (t ^ (p - 1 - r))) t := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht : 0 < t := ht
        by_cases h : y ≤ t
        · simp only [K, mem_ofPred_eq, h, indicator_of_mem, mem_Ici]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show B / (t / 2) = 2 * B / t by field_simp, Real.div_rpow (by positivity) ht.le,
            Real.rpow_sub ht (p - 1) r]
          field_simp
        · simp [K, h]
    _ = ENNReal.ofReal ((2 * B) ^ r * p * y ^ r) * ∫⁻ t in Ioi y, ENNReal.ofReal (t ^ (p - 1 - r)) := by
        rw [setLIntegral_indicator measurableSet_Ici, inter_eq_left.mpr fun t ht => hy.trans_le ht,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_congr Ioi_ae_eq_Ici.symm]
    _ = _ := by
        rw [beyond (by linarith) hy, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (div_nonneg (by positivity) (by linarith))]
        congr 1
        rw [show p - 1 - r + 1 = p - r by ring, Real.rpow_sub hy, neg_sub]
        have : r - p ≠ 0 := by linarith
        field_simp

/-- The constant in the integrated bound. For `r = ∞` and `B = 0` the bound `1` is used. -/
def power (A B : ℝ≥0) (p : ℝ) (r : ℝ≥0∞) : ℝ :=
  if r = ∞ then
    let b : ℝ := if B = 0 then 1 else B
    2 * A * p / (p - 1) * (1 / (2 * b)) ^ (1 - p)
  else 2 * A * p / (p - 1) + (2 * B) ^ r.toReal * p / (r.toReal - p)

/-- The constant, which depends only on `A, B, p, r`. -/
def const (A B : ℝ≥0) (p : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (power A B p r) ^ (1 / p)

/-- Steps 2 and 3, for the absolute value `S f = |T f|` with values in `[0, ∞]`. -/
theorem core {S : (α → E) → β → ℝ≥0∞} {r : ℝ≥0∞} {A B : ℝ≥0}
    (hm : ∀ f, InSum μ r f → AEMeasurable (S f) ν)
    (hsub : ∀ f g, InSum μ r f → InSum μ r g → ∀ᵐ x ∂ν, S (f + g) x ≤ S f x + S g x)
    (hA : ∀ f, MemLp f 1 μ → ∀ t : ℝ, 0 < t →
      ν {x | ENNReal.ofReal t < S f x} ≤ ENNReal.ofReal (A / t) * eLpNorm f 1 μ)
    (hB : r ≠ ∞ → ∀ f, MemLp f r μ → ∀ t : ℝ, 0 < t →
      ν {x | ENNReal.ofReal t < S f x} ≤ (ENNReal.ofReal (B / t) * eLpNorm f r μ) ^ r.toReal)
    (hB' : r = ∞ → ∀ f, MemLp f ∞ μ → ∀ᵐ x ∂ν, S f x ≤ B * eLpNorm f ∞ μ)
    {p : ℝ} (hp : 1 < p) (hr : ENNReal.ofReal p < r) {f : α → E} (hf : MemLp f (.ofReal p) μ) :
    AEMeasurable (S f) ν ∧
    (∫⁻ x, S f x ^ p ∂ν) ^ (1 / p) ≤ const A B p r * eLpNorm f (.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hfm := hf.aestronglyMeasurable
  have mem : InSum μ r f := ⟨_, _, large_mem hp hf one_pos, small_mem hp hf one_pos hr,
    (large_add_small f 1).symm⟩
  refine ⟨hm f mem, ?_⟩
  have nf : eLpNorm f (.ofReal p) μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa) (by simp) hfm, ENNReal.toReal_ofReal hp0.le]
    simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [nf, const, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [levels hp0 (hm f mem)]
  -- the first weak bound, for the large part
  have one {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
      ν {x | ENNReal.ofReal (t / 2) < S (large f s) x} ≤
        ENNReal.ofReal (A / (t / 2)) * ∫⁻ x, ‖large f s x‖ₑ ∂μ := by
    have := hA _ (large_mem hp hf hs) (t / 2) (by positivity)
    rwa [eLpNorm_one_eq_lintegral_eNorm (large_meas hfm s)] at this
  by_cases hr' : r = ∞
  · -- Step 3
    subst hr'
    set b : ℝ := if B = 0 then 1 else B with hb
    have b0 : 0 < b := by
      rw [hb]; split_ifs with h
      · exact one_pos
      · exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h)
    have Bb : (B : ℝ) ≤ b := by rw [hb]; split_ifs with h <;> simp [h]
    set a := 1 / (2 * b)
    have a0 : 0 < a := by positivity
    have none {t : ℝ} (ht : 0 < t) : ν {x | ENNReal.ofReal (t / 2) < S (small f (a * t)) x} = 0 := by
      have k := hB' rfl _ (small_mem hp hf (mul_pos a0 ht) hr)
      have bd : eLpNorm (small f (a * t)) ∞ μ ≤ ENNReal.ofReal (a * t) := by
        rw [eLpNorm_exponent_top (small_meas hfm _)]
        refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x => ?_)
        by_cases h : ‖f x‖ ≤ a * t
        · simp [small, h]
        · simp [small, h]; positivity
      refine measure_mono_null (t := {x | ¬ S (small f (a * t)) x ≤ B * eLpNorm (small f (a * t)) ∞ μ})
        (fun x hx hc => ?_) (ae_iff.mp k)
      refine (hx.trans_le (hc.trans (mul_le_mul' le_rfl bd))).not_ge ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul B.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right Bb (by positivity)).trans_eq ?_)
      simp only [a]; field_simp
    calc _ ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
          (ENNReal.ofReal (A / (t / 2)) * ∫⁻ x, ‖large f (a * t) x‖ₑ ∂μ) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => by
            gcongr
            refine (split hsub hp hf hr (mul_pos a0 ht) ht).trans ?_
            rw [none ht, add_zero]
            exact one (mul_pos a0 ht) ht
      _ = _ := by rw [first_term hfm hp A.coe_nonneg a0]; simp [power, a, hb]
  · -- Step 2
    have pr : p < r.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hp0.le hr').mp hr
    have r0 : 0 < r.toReal := by linarith
    have two {t : ℝ} (ht : 0 < t) : ν {x | ENNReal.ofReal (t / 2) < S (small f (1 * t)) x} ≤
        ENNReal.ofReal ((B / (t / 2)) ^ r.toReal) *
          ∫⁻ x, ENNReal.ofReal (‖small f (1 * t) x‖ ^ r.toReal) ∂μ := by
      have := hB hr' _ (small_mem hp hf (mul_pos one_pos ht) hr) (t / 2) (by positivity)
      rw [ENNReal.mul_rpow_of_nonneg _ _ r0.le, eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (zero_le.trans_lt hr).ne' hr' (small_meas hfm _), ← ENNReal.rpow_mul,
        one_div_mul_cancel r0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) r0.le] at this
      simpa only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) r0.le] using this
    have msm : Measurable fun t : ℝ => ENNReal.ofReal (p * t ^ (p - 1)) := by fun_prop
    calc _ ≤ ∫⁻ t in Ioi (0:ℝ), (ENNReal.ofReal (p * t ^ (p - 1)) *
            (ENNReal.ofReal (A / (t / 2)) * ∫⁻ x, ‖large f (1 * t) x‖ₑ ∂μ) +
          ENNReal.ofReal (p * t ^ (p - 1)) * (ENNReal.ofReal ((B / (t / 2)) ^ r.toReal) *
            ∫⁻ x, ENNReal.ofReal (‖small f (1 * t) x‖ ^ r.toReal) ∂μ)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => by
            rw [← mul_add]
            gcongr
            exact (split hsub hp hf hr (mul_pos one_pos ht) ht).trans
              (add_le_add (one (mul_pos one_pos ht) ht) (two ht))
      _ = _ := by
          have mono : Antitone fun t : ℝ => ∫⁻ x, ‖large f (1 * t) x‖ₑ ∂μ := fun s t h =>
            lintegral_mono fun x => by
              by_cases k : 1 * t < ‖f x‖
              · have : 1 * s < ‖f x‖ := by linarith
                simp only [large, mem_ofPred_eq, k, this, indicator_of_mem]; rfl
              · have : large f (1 * t) x = 0 := by simp only [large, mem_ofPred_eq, k, not_false_eq_true, indicator_of_notMem]
                rw [this, eNorm_zero]; exact zero_le
          have mm : Measurable fun t : ℝ => ENNReal.ofReal (p * t ^ (p - 1)) *
              (ENNReal.ofReal (A / (t / 2)) * ∫⁻ x, ‖large f (1 * t) x‖ₑ ∂μ) :=
            msm.mul (Measurable.mul (by fun_prop) mono.measurable)
          rw [lintegral_add_left mm,
            first_term hfm hp A.coe_nonneg one_pos, second_term hfm hp pr B.coe_nonneg, ← add_mul,
            Real.one_rpow, mul_one, ← ENNReal.ofReal_add
              (div_nonneg (by positivity) (by linarith)) (div_nonneg (by positivity) (by linarith))]
          simp [power, hr']

/-- Part (a). The constant is `const A B p r`. -/
theorem interpolation {T : (α → E) → β → F} {r : ℝ≥0∞} {A B : ℝ≥0}
    (hm : ∀ f, InSum μ r f → AEStronglyMeasurable (T f) ν)
    (hsub : ∀ f g, InSum μ r f → InSum μ r g → ∀ᵐ x ∂ν, ‖T (f + g) x‖ ≤ ‖T f x‖ + ‖T g x‖)
    (hA : ∀ f, MemLp f 1 μ → ∀ t : ℝ, 0 < t →
      ν {x | t < ‖T f x‖} ≤ ENNReal.ofReal (A / t) * eLpNorm f 1 μ)
    (hB : r ≠ ∞ → ∀ f, MemLp f r μ → ∀ t : ℝ, 0 < t →
      ν {x | t < ‖T f x‖} ≤ (ENNReal.ofReal (B / t) * eLpNorm f r μ) ^ r.toReal)
    (hB' : r = ∞ → ∀ f, MemLp f ∞ μ → eLpNorm (T f) ∞ ν ≤ B * eLpNorm f ∞ μ)
    {p : ℝ} (hp : 1 < p) (hr : ENNReal.ofReal p < r) :
    const A B p r < ∞ ∧ ∀ f : α → E, MemLp f (.ofReal p) μ →
      eLpNorm (T f) (.ofReal p) ν ≤ const A B p r * eLpNorm f (.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  refine ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top, fun f hf => ?_⟩
  have lv (g : α → E) {t : ℝ} (ht : 0 < t) :
      {x | ENNReal.ofReal t < ‖T g x‖ₑ} = {x | t < ‖T g x‖} := by
    ext x; simp only [mem_ofPred_eq, ← ofReal_norm]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le
  obtain ⟨-, h⟩ := core (ν := ν) (S := fun f x => ‖T f x‖ₑ) (fun f hf => (hm f hf).eNorm)
    (fun f g hf hg => (hsub f g hf hg).mono fun x hx => by
      simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hx)
    (fun f hf t ht => by rw [lv f ht]; exact hA f hf t ht)
    (fun h f hf t ht => by rw [lv f ht]; exact hB h f hf t ht)
    (fun h f hf => by
      have := hB' h f hf
      rw [eLpNorm_exponent_top (hm f ⟨0, f, .zero, h ▸ hf, (zero_add f).symm⟩)] at this
      exact (ae_le_eLpNormEssSup (f := T f)).mono fun x hx => hx.trans this) hp hr hf
  rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa) (by simp)
    (hm f ⟨_, _, large_mem hp hf one_pos, small_mem hp hf one_pos hr,
    (large_add_small f 1).symm⟩), ENNReal.toReal_ofReal hp0.le]

/-! ### Step 4: the maximal function -/
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The maximal function over balls. -/
def maximal (f : V → E) (x : V) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, (∫⁻ y in ball x r, ‖f y‖ₑ ∂μ) / μ (ball x r)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure] in
lemma maximal_eq (f : V → E) :
    maximal μ f = LebesgueMeasure.Maximal.maximal μ (μ.withDensity fun x => ‖f x‖ₑ) := by
  ext x
  simp only [maximal, LebesgueMeasure.Maximal.maximal, withDensity_apply _ measurableSet_ball]

lemma maximal_measurable (f : V → E) : Measurable (maximal μ f) := by
  rw [maximal_eq]
  refine measurable_of_Ioi fun t => ?_
  rcases eq_or_ne t ∞ with rfl | ht
  · simp
  · exact (LebesgueMeasure.Maximal.level_open μ _ ht).measurableSet

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
lemma maximal_add {f : V → E} (hf : AEStronglyMeasurable f μ) (g : V → E) (x : V) :
    maximal μ (f + g) x ≤ maximal μ f x + maximal μ g x := by
  refine iSup₂_le fun r hr => ?_
  calc _ ≤ ((∫⁻ y in ball x r, ‖f y‖ₑ ∂μ) + ∫⁻ y in ball x r, ‖g y‖ₑ ∂μ) / μ (ball x r) := by
        gcongr
        rw [← lintegral_add_left' hf.eNorm.restrict]
        exact lintegral_mono fun y => eNorm_add_le _ _
    _ ≤ _ := by
        rw [ENNReal.add_div]
        exact add_le_add (le_iSup₂ (f := fun r (_ : 0 < r) => (∫⁻ y in ball x r, ‖f y‖ₑ ∂μ) / μ (ball x r)) r hr)
          (le_iSup₂ (f := fun r (_ : 0 < r) => (∫⁻ y in ball x r, ‖g y‖ₑ ∂μ) / μ (ball x r)) r hr)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
lemma maximal_le {f : V → E} (hf : AEStronglyMeasurable f μ) (x : V) :
    maximal μ f x ≤ eLpNorm f ∞ μ := by
  refine iSup₂_le fun r hr => ENNReal.div_le_of_le_mul ?_
  rw [eLpNorm_exponent_top hf]
  calc _ ≤ ∫⁻ _ in ball x r, eLpNormEssSup f μ ∂μ :=
        lintegral_mono_ae (ae_restrict_of_ae (ae_le_eLpNormEssSup (f := f)))
    _ = _ := setLIntegral_const _ _

/-- The constant for the maximal function in the dimension `n`. -/
def maxConst (n : ℕ) (p : ℝ) : ℝ≥0∞ := const (3 ^ n) 1 p ∞

/-- Part (b), for every finite-dimensional real normed space. The constant depends on the dimension and on `p`. -/
theorem maximal_bound {p : ℝ} (hp : 1 < p) :
    maxConst (Module.finrank ℝ V) p < ∞ ∧ ∀ f : V → E, MemLp f (.ofReal p) μ →
      eLpNorm (maximal μ f) (.ofReal p) μ ≤
        maxConst (Module.finrank ℝ V) p * eLpNorm f (.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  refine ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top, fun f hf => ?_⟩
  have mem {f : V → E} (h : InSum μ ∞ f) : AEStronglyMeasurable f μ := by
    obtain ⟨g, h, hg, hh, rfl⟩ := h
    exact hg.aestronglyMeasurable.add hh.aestronglyMeasurable
  obtain ⟨m, h⟩ := core (μ := μ) (ν := μ) (S := fun f : V → E => maximal μ f) (r := ∞)
    (A := 3 ^ Module.finrank ℝ V) (B := 1)
    (fun f _ => (maximal_measurable μ f).aemeasurable)
    (fun f g hf _ => .of_forall (maximal_add μ (mem hf) g))
    (fun f hf t ht => by
      rw [maximal_eq]
      refine (LebesgueMeasure.Maximal.weak μ _ (ENNReal.ofReal_pos.mpr ht).ne'
        ENNReal.ofReal_ne_top).trans_eq ?_
      rw [withDensity_apply _ .univ, Measure.restrict_univ,
        eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, LebesgueMeasure.Maximal.factor,
        ENNReal.ofReal_div_of_pos ht]
      simp only [NNReal.coe_pow, NNReal.coe_ofNat, div_eq_mul_inv]
      ring)
    (fun h => absurd rfl h)
    (fun _ f hf => .of_forall fun x => by simpa using maximal_le μ hf.aestronglyMeasurable x)
    hp ENNReal.ofReal_lt_top hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa) (by simp) m.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  exact h
end

/-! ### Both parts -/

universe u₁ u₂ u₃ u₄ u₅

/-- ana.sobolev.marcinkiewicz.proof. (a) For `1 < p < r ≤ ∞` there is a constant that depends only on
`A, B, p, r` with `‖Tf‖_p ≤ C‖f‖_p`, for all σ-finite measures and all sublinear maps `T` on
`L¹ + L^r` with the two weak bounds. (b) There is a constant that depends only on `n` and `p` with
`‖Mf‖_p ≤ C‖f‖_p` on `ℝⁿ`, for `1 < p < ∞`. -/
theorem marcinkiewicz :
    (∀ (A B : ℝ≥0) (p : ℝ) (r : ℝ≥0∞), 1 < p → ENNReal.ofReal p < r → ∃ C : ℝ≥0,
      ∀ (α : Type u₁) (β : Type u₂) [MeasurableSpace α] [MeasurableSpace β]
        (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
        (E : Type u₃) (F : Type u₄) [NormedAddCommGroup E] [NormedAddCommGroup F]
        (T : (α → E) → β → F),
        (∀ f, InSum μ r f → AEStronglyMeasurable (T f) ν) →
        (∀ f g, InSum μ r f → InSum μ r g → ∀ᵐ x ∂ν, ‖T (f + g) x‖ ≤ ‖T f x‖ + ‖T g x‖) →
        (∀ f, MemLp f 1 μ → ∀ t : ℝ, 0 < t →
          ν {x | t < ‖T f x‖} ≤ ENNReal.ofReal (A / t) * eLpNorm f 1 μ) →
        (r ≠ ∞ → ∀ f, MemLp f r μ → ∀ t : ℝ, 0 < t →
          ν {x | t < ‖T f x‖} ≤ (ENNReal.ofReal (B / t) * eLpNorm f r μ) ^ r.toReal) →
        (r = ∞ → ∀ f, MemLp f ∞ μ → eLpNorm (T f) ∞ ν ≤ B * eLpNorm f ∞ μ) →
        ∀ f : α → E, MemLp f (.ofReal p) μ →
          eLpNorm (T f) (.ofReal p) ν ≤ C * eLpNorm f (.ofReal p) μ) ∧
    (∀ (n : ℕ) (p : ℝ), 1 < p → ∃ C : ℝ≥0, ∀ (E : Type u₅) [NormedAddCommGroup E]
      (f : EuclideanSpace ℝ (Fin n) → E), MemLp f (.ofReal p) volume →
        eLpNorm (maximal volume f) (.ofReal p) volume ≤ C * eLpNorm f (.ofReal p) volume) := by
  refine ⟨fun A B p r hp hr => ⟨(const A B p r).toNNReal, ?_⟩,
    fun n p hp => ⟨(maxConst n p).toNNReal, fun E _ f hf => ?_⟩⟩
  · intro α β _ _ μ ν _ _ E F _ _ T hm hsub hA hB hB' f hf
    obtain ⟨fin, h⟩ := interpolation hm hsub hA hB hB' hp hr
    rw [ENNReal.coe_toNNReal fin.ne]
    exact h f hf
  · obtain ⟨fin, h⟩ := maximal_bound (volume : Measure (EuclideanSpace ℝ (Fin n))) (E := E) hp
    rw [finrank_euclideanSpace_fin] at fin h
    rw [ENNReal.coe_toNNReal fin.ne]
    exact h f hf

end Arche.Lessons.SobolevSpaces.Marcinkiewicz

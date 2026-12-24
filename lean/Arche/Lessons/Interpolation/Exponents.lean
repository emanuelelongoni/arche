import Arche.Lessons.Interpolation.SharedB

open MeasureTheory Measure Filter Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.Exponents
open SharedB

variable {n : ℕ}

/-- The test functions of the problem: bounded, measurable, nonnegative, and zero outside of a
bounded set. -/
def Test (f : Space n → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∃ B, ∀ x, f x ≤ B) ∧ ∃ R, ∀ x, R < ‖x‖ → f x = 0

/-- The convolution. -/
def conv (f g : Space n → ℝ) (x : Space n) : ℝ := ∫ y, f y * g (x - y)

/-- The inner integral in part (b), with values in `[0,∞]`. -/
def inner (α : ℝ) (f : Space n → ℝ) (x : Space n) : ℝ≥0∞ :=
  ∫⁻ y, .ofReal (f y / ‖x - y‖ ^ ((n : ℝ) - α))

/-- An integral after a change of scale. -/
lemma scale (F : Space n → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, F (s • x) = .ofReal (s ^ (-(n : ℝ))) * ∫⁻ x, F x := by
  have h := map_addHaar_smul (volume : Measure (Space n)) hs.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h
  have e := (Homeomorph.smulOfNeZero s hs.ne' : Space n ≃ₜ Space n).measurableEmbedding.lintegral_map
    (μ := volume) F
  have : (⇑(Homeomorph.smulOfNeZero s hs.ne' : Space n ≃ₜ Space n)) = fun x => s • x := rfl
  rw [this, h, lintegral_smul_measure] at e
  rw [← e, Real.rpow_neg hs.le, Real.rpow_natCast, smul_eq_mul]

/-- The same for a root of an integral of a power, with a factor in front. -/
lemma scale_norm (F : Space n → ℝ≥0∞) {s q a : ℝ} (hs : 0 < s) (hq : 0 < q) :
    (∫⁻ x, (.ofReal (s ^ a) * F (s • x)) ^ q) ^ (1 / q) =
      .ofReal (s ^ (a - n / q)) * (∫⁻ x, F x ^ q) ^ (1 / q) := by
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
    scale (fun x => F x ^ q) hs, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← Real.rpow_mul hs.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs]
  congr 3; ring

lemma norm_eq {f : Space n → ℝ} {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (.ofReal p) volume = (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le]

/-- Step 1. The norm of a scaled function. -/
lemma scaled {f : Space n → ℝ} (hf : Measurable f) {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    eLpNorm (fun x => f (s • x)) (.ofReal p) volume =
      .ofReal (s ^ (-(n / p))) * eLpNorm f (.ofReal p) volume := by
  have hm : Measurable fun x => f (s • x) := hf.comp (measurable_const_smul s)
  rw [norm_eq hp hf.aestronglyMeasurable, norm_eq hp hm.aestronglyMeasurable]
  have := scale_norm (fun x => ‖f x‖ₑ) (a := 0) hs hp
  simpa using this

/-- An inequality between powers of the scale for all scales forces equal exponents. -/
lemma forced {a b : ℝ} {K L : ℝ≥0∞} (hK : K ≠ 0) (hL : L ≠ ∞)
    (h : ∀ s : ℝ, 0 < s → .ofReal (s ^ a) * K ≤ .ofReal (s ^ b) * L) : a = b := by
  by_contra hab
  have c0 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have Kt : K ≠ ∞ := by
    have := h 1 one_pos
    simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at this
    exact ne_top_of_le_ne_top hL this
  have k0 : 0 < K.toReal := ENNReal.toReal_pos hK Kt
  let d := L.toReal / K.toReal + 1
  have d0 : 0 < d := by positivity
  let s := d ^ (1 / (a - b))
  have s0 : 0 < s := by positivity
  have pw : s ^ (a - b) = d := by
    simp only [s]
    rw [← Real.rpow_mul d0.le, one_div_mul_cancel c0, Real.rpow_one]
  have := h s s0
  rw [← ENNReal.ofReal_toReal hL, ← ENNReal.ofReal_toReal Kt, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  have e : s ^ a = d * s ^ b := by rw [← pw, ← Real.rpow_add s0]; congr 1; ring
  rw [e, mul_right_comm, mul_comm (s ^ b)] at this
  have := le_of_mul_le_mul_right this (Real.rpow_pos_of_pos s0 b)
  have : d * K.toReal = L.toReal + K.toReal := by simp only [d]; field_simp
  linarith

/-- The unit cube. -/
def cube (n : ℕ) : Set (Space n) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

lemma cube_meas : MeasurableSet (cube n) := by
  have : cube n = ⋂ i, {x : Space n | 0 ≤ x i ∧ x i ≤ 1} := by ext; simp [cube]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have m : Measurable fun x : Space n => x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  exact (measurableSet_le measurable_const m).inter (measurableSet_le m measurable_const)

/-- An open box. -/
lemma box_open (a b : Fin n → ℝ) : IsOpen {x : Space n | ∀ i, a i < x i ∧ x i < b i} := by
  have : {x : Space n | ∀ i, a i < x i ∧ x i < b i} = ⋂ i, {x : Space n | a i < x i ∧ x i < b i} := by
    ext; simp
  rw [this]
  refine isOpen_iInter_of_finite fun i => ?_
  have m : Continuous fun x : Space n => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt continuous_const m).inter (isOpen_lt m continuous_const)

lemma box_pos {a b : Fin n → ℝ} (h : ∀ i, a i < b i) :
    0 < volume {x : Space n | ∀ i, a i < x i ∧ x i < b i} := by
  refine (box_open a b).measure_pos volume ⟨WithLp.toLp 2 fun i => (a i + b i) / 2, fun i => ?_⟩
  constructor
  · change a i < (a i + b i) / 2; linarith [h i]
  · change (a i + b i) / 2 < b i; linarith [h i]

/-- The indicator of the cube. -/
def one (n : ℕ) : Space n → ℝ := (cube n).indicator 1

lemma one_meas : Measurable (one n) := measurable_one.indicator cube_meas

lemma one_nonneg (x : Space n) : 0 ≤ one n x := indicator_nonneg (fun _ _ => zero_le_one) x

lemma one_le (x : Space n) : one n x ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) x

/-- A scaled copy of the indicator is a test function. -/
lemma one_test {s : ℝ} (hs : 0 < s) : Test fun x : Space n => one n (s • x) := by
  refine ⟨one_meas.comp (measurable_const_smul s), fun x => one_nonneg _, ⟨1, fun x => one_le _⟩,
    √n / s, fun x hx => indicator_of_notMem (fun h => ?_) _⟩
  have : ‖s • x‖ ≤ √n := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ‖(s • x) i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (h i).1]
          exact pow_le_one₀ (h i).1 (h i).2
      _ = n := by simp
  rw [norm_smul, Real.norm_of_nonneg hs.le] at this
  rw [div_lt_iff₀ hs] at hx
  linarith

lemma cube_top : volume (cube n) ≠ ∞ := by
  obtain ⟨-, -, -, R, hR⟩ := one_test (n := n) one_pos
  have : cube n ⊆ Metric.closedBall 0 R := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra! h
    have : one n ((1 : ℝ) • x) = 0 := hR x h
    rw [one_smul, one, indicator_of_mem hx] at this
    exact one_ne_zero this
  exact ((measure_mono this).trans_lt measure_closedBall_lt_top).ne

lemma one_fin {p : ℝ} : eLpNorm (one n) (.ofReal p) volume ≠ ∞ :=
  ((memLp_indicator_const (.ofReal p) cube_meas.nullMeasurableSet (1 : ℝ) (.inr cube_top)).eLpNorm_lt_top).ne

/-- Step 2. The convolution of scaled functions. -/
lemma conv_scaled (f g : Space n → ℝ) {s : ℝ} (hs : 0 < s) (x : Space n) :
    conv (fun y => f (s • y)) (fun y => g (s • y)) x = s ^ (-(n : ℝ)) * conv f g (s • x) := by
  have := integral_comp_smul (volume : Measure (Space n)) (fun y => f y * g (s • x - y)) s
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at this
  simp only [conv, smul_sub]
  rw [this, Real.rpow_neg hs.le, Real.rpow_natCast, smul_eq_mul]

/-- The convolution of the cube with itself is positive on the interior of the doubled cube. -/
lemma conv_pos {x : Space n} (hx : ∀ i, 0 < x i ∧ x i < 2) : 0 < conv (one n) (one n) x := by
  have nn (y : Space n) : 0 ≤ one n y * one n (x - y) := mul_nonneg (one_nonneg _) (one_nonneg _)
  have int : Integrable (fun y => one n y * one n (x - y)) := by
    refine Integrable.mono' (g := one n) ((integrable_indicator_iff cube_meas).mpr
      (integrableOn_const cube_top)) (one_meas.mul (one_meas.comp
        (measurable_const.sub measurable_id))).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (nn y)]
    exact mul_le_of_le_one_right (one_nonneg _) (one_le _)
  rw [conv, integral_pos_iff_support_of_nonneg nn int]
  refine (box_pos (a := fun i => max 0 (x i - 1)) (b := fun i => min 1 (x i)) fun i => ?_).trans_le
    (measure_mono ?_)
  · obtain ⟨h1, h2⟩ := hx i
    exact max_lt (lt_min one_pos h1) (lt_min (by linarith) (by linarith))
  · intro y hy
    have h1 : y ∈ cube n := fun i =>
      ⟨(le_max_left _ _).trans (hy i).1.le, (hy i).2.le.trans (min_le_left _ _)⟩
    have h2 : x - y ∈ cube n := by
      intro i
      have a := (le_max_right _ _).trans_lt (hy i).1
      have b := (hy i).2.trans_le (min_le_right _ _)
      change 0 ≤ x i - y i ∧ x i - y i ≤ 1
      constructor <;> linarith
    rw [Function.mem_support, one, indicator_of_mem h1, indicator_of_mem h2]
    simp

lemma conv_meas {f g : Space n → ℝ} (hf : Measurable f) (hg : Measurable g) :
    AEStronglyMeasurable (conv f g) volume := by
  have : AEStronglyMeasurable (fun z : Space n × Space n => f z.2 * g (z.1 - z.2))
      (volume.prod volume) :=
    ((hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  exact this.integral_prod_right'

/-- Step 2, part (a). -/
lemma convolutions (hn : 0 < n) {p q r C : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (h : ∀ f g : Space n → ℝ, Test f → Test g → eLpNorm (conv f g) (.ofReal r) volume ≤
      .ofReal C * eLpNorm f (.ofReal p) volume * eLpNorm g (.ofReal q) volume) :
    1 / p + 1 / q = 1 + 1 / r := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have r0 : 0 < r := by linarith
  have cm := conv_meas (n := n) one_meas one_meas
  have K0 : eLpNorm (conv (one n) (one n)) (.ofReal r) volume ≠ 0 := by
    intro e
    rw [eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr r0).ne'] at e
    refine (box_pos (n := n) (a := fun _ => 0) (b := fun _ => 2) fun _ => two_pos).ne' ?_
    refine measure_mono_null ?_ (ae_iff.mp e)
    intro x hx
    exact (conv_pos hx).ne'
  have key := forced (a := -n - n / r) (b := -(n / p) - n / q) K0
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (one_fin (n := n) (p := p)))
      (one_fin (n := n) (p := q)) : ENNReal.ofReal C * _ * _ ≠ ∞) (fun s hs => by
    have := h _ _ (one_test hs) (one_test hs)
    rw [scaled one_meas (by linarith) hs, scaled one_meas (by linarith) hs] at this
    have e : eLpNorm (conv (fun y => one n (s • y)) fun y => one n (s • y)) (.ofReal r) volume =
        .ofReal (s ^ (-n - n / r)) * eLpNorm (conv (one n) (one n)) (.ofReal r) volume := by
      rw [norm_eq r0 cm, ← scale_norm _ hs r0, norm_eq r0
        (conv_meas (one_test hs).1 (one_test hs).1)]
      simp only [conv_scaled _ _ hs, eNorm_mul]
      congr 2
      ext x
      rw [← ofReal_norm (s ^ (-(n : ℝ))), Real.norm_of_nonneg (by positivity)]
    rw [e] at this
    refine this.trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hs, ENNReal.ofReal_mul (by positivity)]
    ring)
  have : n * (1 / p + 1 / q) = n * (1 + 1 / r) := by
    simp only [mul_add, mul_one_div, mul_one]; linarith
  exact mul_left_cancel₀ n0.ne' this

/-- Step 3. The inner integral for a scaled function. -/
lemma inner_scaled (α : ℝ) (f : Space n → ℝ) {s : ℝ} (hs : 0 < s) (x : Space n) :
    inner α (fun y => f (s • y)) x = .ofReal (s ^ (-α)) * inner α f (s • x) := by
  have := scale (fun z => ENNReal.ofReal (s ^ ((n : ℝ) - α)) *
    .ofReal (f z / ‖s • x - z‖ ^ ((n : ℝ) - α))) hs
  conv_rhs at this => rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs,
    show -(n : ℝ) + (n - α) = -α by ring]
  rw [inner, inner, ← this]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le,
    Real.mul_rpow hs.le (norm_nonneg _)]
  congr 1
  have := (Real.rpow_pos_of_pos hs ((n : ℝ) - α)).ne'
  field_simp

lemma inner_pos (hn : 0 < n) (α : ℝ) (x : Space n) : inner α (one n) x ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have m : Measurable fun y => ENNReal.ofReal (one n y / ‖x - y‖ ^ ((n : ℝ) - α)) :=
    (one_meas.div ((measurable_const.sub measurable_id).norm.pow_const _)).ennreal_ofReal
  rw [inner, Ne, lintegral_eq_zero_iff m]
  intro e
  have := box_pos (n := n) (a := fun _ => 0) (b := fun _ => 1) fun _ => one_pos
  refine this.ne' (measure_mono_null ?_
    (measure_union_null (ae_iff.mp e) (measure_singleton x)))
  intro y hy
  by_cases hyx : y = x
  · exact .inr hyx
  · left
    have h1 : y ∈ cube n := fun i => ⟨(hy i).1.le, (hy i).2.le⟩
    have : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
    change ¬ ENNReal.ofReal _ = 0
    rw [one, indicator_of_mem h1]
    exact (ENNReal.ofReal_pos.mpr (by simp only [Pi.one_apply]; positivity)).ne'

lemma inner_meas (α : ℝ) : Measurable (inner α (one n)) := by
  have : Measurable fun z : Space n × Space n =>
      ENNReal.ofReal (one n z.2 / ‖z.1 - z.2‖ ^ ((n : ℝ) - α)) :=
    ((one_meas.comp measurable_snd).div (kernel_measurable _)).ennreal_ofReal
  exact this.lintegral_prod_right'

/-- Step 3, part (b). -/
lemma potentials {α p q C : ℝ} (h0 : 0 < α) (hn : α < n) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : ∀ f : Space n → ℝ, Test f → (∫⁻ x, inner α f x ^ q) ^ (1 / q) ≤
      .ofReal C * eLpNorm f (.ofReal p) volume) : 1 / q = 1 / p - α / n := by
  have n0 : (0 : ℝ) < n := h0.trans hn
  have n0' : 0 < n := by exact_mod_cast n0
  have q0 : 0 < q := by linarith
  have K0 : (∫⁻ x, inner α (one n) x ^ q) ^ (1 / q) ≠ 0 := by
    intro e
    rw [ENNReal.rpow_eq_zero_iff_of_pos (by positivity),
      lintegral_eq_zero_iff ((inner_meas α).pow_const q)] at e
    have : Nonempty (Fin n) := ⟨⟨0, n0'⟩⟩
    obtain ⟨x, hx⟩ := e.exists
    exact inner_pos n0' α x ((ENNReal.rpow_eq_zero_iff_of_pos q0).mp hx)
  have key := forced (a := -α - n / q) (b := -(n / p)) K0
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (one_fin (n := n) (p := p)) :
      ENNReal.ofReal C * _ ≠ ∞) (fun s hs => by
    have := h _ (one_test hs)
    simp only [inner_scaled α _ hs] at this
    rw [scale_norm _ hs q0, scaled one_meas (by linarith) hs] at this
    exact this.trans_eq (mul_left_comm _ _ _))
  have : n * (1 / q) = n * (1 / p - α / n) := by
    rw [mul_sub, mul_div_cancel₀ _ n0.ne', mul_one_div, mul_one_div]; linarith
  exact mul_left_cancel₀ n0.ne' this

/-- x.ana.interpolation.exponents.solution. Both parts: the exponents are forced. -/
theorem certificate {n : ℕ} (hn : 0 < n) :
    (∀ p q r C : ℝ, 1 ≤ p → 1 ≤ q → 1 ≤ r →
      (∀ f g : Space n → ℝ, Test f → Test g → eLpNorm (conv f g) (.ofReal r) volume ≤
        .ofReal C * eLpNorm f (.ofReal p) volume * eLpNorm g (.ofReal q) volume) →
      1 / p + 1 / q = 1 + 1 / r) ∧
    ∀ α p q C : ℝ, 0 < α → α < n → 1 ≤ p → 1 ≤ q →
      (∀ f : Space n → ℝ, Test f → (∫⁻ x, inner α f x ^ q) ^ (1 / q) ≤
        .ofReal C * eLpNorm f (.ofReal p) volume) →
      1 / q = 1 / p - α / n :=
  ⟨fun _ _ _ _ hp hq hr h => convolutions hn hp hq hr h,
    fun _ _ _ _ h0 h1 hp hq h => potentials h0 h1 hp hq h⟩

end Arche.Lessons.Interpolation.Exponents


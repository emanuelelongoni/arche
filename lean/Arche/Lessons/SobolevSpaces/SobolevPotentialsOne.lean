import Arche.Lessons.SobolevSpaces.Marcinkiewicz
import Arche.Lessons.SobolevSpaces.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
Step 5 of the proof of Sobolev's inequality by potentials: the exponent `p = 1`. The pointwise bound
of step 3 is the definition `Pointwise`. It is proved in `SobolevPotentials.lean`, which applies the
result `test_one` of this file. From it we get a weak inequality, and from the weak inequality for
smooth truncations of `f` the full one (Maz'ya).
-/

noncomputable section
namespace Arche.Lessons.SobolevSpaces.SobolevPotentialsOne
open MeasureTheory Filter Topology Set
open Arche.Lessons.SobolevSpaces.Basic Arche.Lessons.LebesgueMeasure
open Arche.Lessons.SobolevSpaces.Marcinkiewicz (maximal)
open scoped ENNReal NNReal Gradient

variable {n : ℕ} {c : ℝ≥0∞}

/-- The weak bound for the maximal function. -/
lemma maximal_weak (f : E n → E n) (hf : Measurable f) {t : ℝ≥0∞} (t0 : t ≠ 0) (tt : t ≠ ∞) :
    volume {x : E n | t < maximal volume f x} ≤ Maximal.factor (E n) * (eLpNorm f 1 volume / t) := by
  rw [Marcinkiewicz.maximal_eq]
  refine (Maximal.weak volume _ t0 tt).trans_eq ?_
  rw [withDensity_apply _ .univ, Measure.restrict_univ, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]

/-- The bound of step 3 for `p = 1`: `|f| ≤ c (M|∇f|)^{1-1/n} ‖∇f‖₁^{1/n}` almost everywhere, for all
test functions. `SobolevPotentials.pointwise` proves it. -/
def Pointwise (n : ℕ) (c : ℝ≥0∞) : Prop := ∀ f : E n → ℝ, IsTest univ f → ∀ᵐ x : E n,
  ‖f x‖ₑ ≤ c * (maximal volume (∇ f) x ^ (1 - 1 / (n : ℝ)) * eLpNorm (∇ f) 1 volume ^ (1 / (n : ℝ)))

/-- The constant of the weak inequality. -/
def weakConst (n : ℕ) (c : ℝ≥0∞) : ℝ≥0∞ := Maximal.factor (E n) * (2 * c ^ ((n : ℝ) / (n - 1)))

/-- The weak inequality `λ(|f| ≥ t) ≤ C (‖∇f‖₁/t)^{p*}`, with `p* = n/(n-1)`. -/
lemma weak_one (n1 : (1 : ℝ) < n) (c0 : c ≠ 0) (ct : c ≠ ∞) (pw : Pointwise n c)
    {f : E n → ℝ} (hf : IsTest univ f) {t : ℝ≥0∞} (t0 : t ≠ 0)
    (tt : t ≠ ∞) : volume {x | t ≤ ‖f x‖ₑ} ≤
      weakConst n c * (eLpNorm (∇ f) 1 volume / t) ^ ((n : ℝ) / (n - 1)) := by
  have d0 : (0 : ℝ) < n - 1 := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have pw := pw f hf
  have Nt : eLpNorm (∇ f) 1 volume ≠ ∞ := (hf.grad_memLp volume).eLpNorm_ne_top
  have mg : Measurable (∇ f) := (continuous_grad (hf.smooth.of_le (by simp))).measurable
  set N := eLpNorm (∇ f) 1 volume
  let q : ℝ := n / (n - 1)
  have q0 : 0 < q := by positivity
  have q1 : 0 < q - 1 := by
    have : q - 1 = 1 / (n - 1) := by simp only [q]; field_simp; ring
    rw [this]; positivity
  have cqt : c ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg q0.le ct
  have cq0 : c ^ q ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, c0, q0.not_gt]
  have tq0 : t ^ q ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, t0, q0.not_gt]
  have tqt : t ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg q0.le tt
  rcases eq_or_ne N 0 with hN | hN
  · -- the gradient is `0`, and so is the function
    refine le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.mpr ?_) zero_le
    filter_upwards [pw] with x hx h
    rw [hN, ENNReal.zero_rpow_of_pos (by positivity), mul_zero, mul_zero] at hx
    exact t0 (nonpos_iff_eq_zero.mp (h.trans hx))
  -- `Mg ≥ s` where `|f| ≥ t`
  let A := c ^ q * N ^ (q - 1)
  have A0 : A ≠ 0 := mul_ne_zero cq0 (by simp [ENNReal.rpow_eq_zero_iff, hN, q1.not_gt])
  have At : A ≠ ∞ := ENNReal.mul_ne_top cqt (ENNReal.rpow_ne_top_of_nonneg q1.le Nt)
  let s := t ^ q / A
  have s0 : s ≠ 0 := ENNReal.div_ne_zero.mpr ⟨tq0, At⟩
  have st : s ≠ ∞ := ENNReal.div_ne_top tqt A0
  have low : ∀ᵐ x : E n, t ≤ ‖f x‖ₑ → s ≤ maximal volume (∇ f) x := by
    filter_upwards [pw] with x hx h
    refine ENNReal.div_le_of_le_mul ?_
    refine (ENNReal.rpow_le_rpow (h.trans hx) q0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ q0.le, ENNReal.mul_rpow_of_nonneg _ _ q0.le, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul]
    have e1 : (1 - 1 / (n : ℝ)) * q = 1 := by simp only [q]; field_simp
    have e2 : 1 / (n : ℝ) * q = q - 1 := by simp only [q]; field_simp; ring
    rw [e1, e2, ENNReal.rpow_one]
    simp only [A]; ring
  calc volume {x | t ≤ ‖f x‖ₑ} ≤ volume {x : E n | s / 2 < maximal volume (∇ f) x} :=
        measure_mono_ae (low.mono fun x hx h => (ENNReal.half_lt_self s0 st).trans_le (hx h))
    _ ≤ Maximal.factor (E n) * (N / (s / 2)) := maximal_weak _ mg (by simp [s0]) (by finiteness)
    _ = _ := by
        have e : (s / 2)⁻¹ = (t ^ q)⁻¹ * A * 2 := by
          simp only [s, div_eq_mul_inv]
          rw [ENNReal.mul_inv (.inr (by simp)) (.inr (by simp)), inv_inv,
            ENNReal.mul_inv (.inl tq0) (.inl tqt), inv_inv]
        have e' : N ^ q = N * N ^ (q - 1) := by
          nth_rw 2 [← ENNReal.rpow_one N]
          rw [← ENNReal.rpow_add _ _ hN Nt]; ring_nf
        rw [weakConst, show (n : ℝ) / (n - 1) = q from rfl, div_eq_mul_inv, e, div_eq_mul_inv,
          ENNReal.mul_rpow_of_nonneg _ _ q0.le, ENNReal.inv_rpow, e']
        simp only [A]; ring

/-- `s ↦ φ(|s|)`, where `φ` is smooth and increasing, `0` for `s ≤ 1` and `1` for `s ≥ 2`. -/
def cut (s : ℝ) : ℝ := Real.smoothTransition (|s| - 1)

lemma cut_zero {s : ℝ} (h : |s| ≤ 1) : cut s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma cut_one {s : ℝ} (h : 2 ≤ |s|) : cut s = 1 := Real.smoothTransition.one_of_one_le (by linarith)

/-- `φ(|s|)` is smooth, since it is `0` near the point `0`. -/
lemma cut_smooth : ContDiff ℝ (⊤ : ℕ∞) cut := by
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases lt_or_ge |s| 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.tendsto s).eventually_lt_const h] with y hy
    exact cut_zero hy.le
  · have s0 : s ≠ 0 := by rintro rfl; norm_num at h
    exact Real.smoothTransition.contDiffAt.comp s ((contDiffAt_abs s0).sub contDiffAt_const)

/-- The slope is zero outside of the layer `1 ≤ |s| < 2`, where the function has an extreme value. -/
lemma slope_zero {s : ℝ} (h : ¬ (1 ≤ |s| ∧ |s| < 2)) : deriv cut s = 0 := by
  rcases lt_or_ge |s| 1 with a | a
  · exact IsLocalMin.deriv_eq_zero (.of_forall fun y => (cut_zero a.le).trans_le (Real.smoothTransition.nonneg _))
  · have b : 2 ≤ |s| := by by_contra b; exact h ⟨a, not_le.mp b⟩
    exact IsLocalMax.deriv_eq_zero (.of_forall fun y => (Real.smoothTransition.le_one _).trans_eq (cut_one b).symm)

lemma slope_bound : ∃ L : ℝ≥0, ∀ s, ‖deriv cut s‖₊ ≤ L := by
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (cut_smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨L.toNNReal, fun s => ?_⟩
  by_cases h : 1 ≤ |s| ∧ |s| < 2
  · exact NNReal.le_toNNReal_of_coe_le (hL s (abs_le.mp h.2.le))
  · simp [slope_zero h]

/-- The bound of the slope, a fixed number. -/
def slope : ℝ≥0 := slope_bound.choose

/-- The set `E_k = {2^k ≤ |f| < 2^{k+1}}`, for `a = 2^k`. -/
def layer (f : E n → ℝ) (a : ℝ) : Set (E n) := {x | a ≤ |f x| ∧ |f x| < 2 * a}

lemma layer_meas {f : E n → ℝ} (hf : Continuous f) (a : ℝ) : MeasurableSet (layer f a) :=
  (measurableSet_le measurable_const hf.abs.measurable).inter (measurableSet_lt hf.abs.measurable measurable_const)

/-- The function `f_k = 2^k φ(2^{-k}|f|)` is a test function, and its gradient is at most `C |∇f|`
on `E_k` and `0` elsewhere. -/
lemma truncate {f : E n → ℝ} (hf : IsTest univ f) {a : ℝ} (ha : 0 < a) :
    IsTest univ (fun x => a * cut (a⁻¹ * f x)) ∧
    ∀ x, ‖∇ (fun x => a * cut (a⁻¹ * f x)) x‖ₑ ≤ (layer f a).indicator (fun x => slope * ‖∇ f x‖ₑ) x := by
  refine ⟨⟨contDiff_const.mul (cut_smooth.comp (contDiff_const.mul hf.smooth)),
    hf.compact.comp_left (g := fun s => a * cut (a⁻¹ * s)) (by simp [cut_zero]), subset_univ _⟩, fun x => ?_⟩
  have d : HasFDerivAt (fun x => a * cut (a⁻¹ * f x)) (deriv cut (a⁻¹ * f x) • fderiv ℝ f x) x := by
    have h1 := (hf.smooth.differentiable (by simp) x).hasFDerivAt.const_mul a⁻¹
    have h2 := (cut_smooth.differentiable (by simp) (a⁻¹ * f x)).hasDerivAt
    convert (h2.comp_hasFDerivAt x h1).const_mul a using 1
    · rfl
    · rw [smul_comm (deriv cut _), smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have e : ‖∇ (fun x => a * cut (a⁻¹ * f x)) x‖ₑ = ‖deriv cut (a⁻¹ * f x)‖ₑ * ‖∇ f x‖ₑ := by
    rw [← ofReal_norm, norm_grad, d.fderiv, norm_smul, ← norm_grad, ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm, ofReal_norm]
  have ab : |a⁻¹ * f x| = |f x| / a := by rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]; ring
  rw [e]
  by_cases h : x ∈ layer f a
  · rw [indicator_of_mem h]
    gcongr
    exact ENNReal.coe_le_coe.mpr (slope_bound.choose_spec _)
  · rw [indicator_of_notMem h, slope_zero, eNorm_zero, zero_mul]
    rwa [ab, le_div_iff₀ ha, div_lt_iff₀ ha, one_mul]

/-- On `E_{k+1}` we have `f_k = 2^k`, and the weak inequality for `f_k` bounds the volume. -/
lemma layer_volume (n1 : (1 : ℝ) < n) (c0 : c ≠ 0) (ct : c ≠ ∞) (pw : Pointwise n c)
    {f : E n → ℝ} (hf : IsTest univ f) {a : ℝ} (ha : 0 < a) :
    volume (layer f (2 * a)) ≤ weakConst n c *
      (slope * (∫⁻ x in layer f a, ‖∇ f x‖ₑ) / ENNReal.ofReal a) ^ ((n : ℝ) / (n - 1)) := by
  obtain ⟨tk, gk⟩ := truncate hf ha
  have mk : Measurable (∇ fun x => a * cut (a⁻¹ * f x)) := (continuous_grad (tk.smooth.of_le (by simp))).measurable
  calc _ ≤ volume {x | ENNReal.ofReal a ≤ ‖a * cut (a⁻¹ * f x)‖ₑ} := by
        refine measure_mono fun x hx => ?_
        have : 2 ≤ |a⁻¹ * f x| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div, le_div_iff₀ ha]; exact hx.1
        rw [mem_ofPred_eq, cut_one this, mul_one, Real.eNorm_of_nonneg ha.le]
    _ ≤ _ := weak_one n1 c0 ct pw tk (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
    _ ≤ _ := by
        have : 0 < (n : ℝ) - 1 := by linarith
        gcongr
        rw [eLpNorm_one_eq_lintegral_eNorm mk.aestronglyMeasurable,
          ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← lintegral_indicator (layer_meas hf.smooth.continuous a)]
        exact lintegral_mono gk

/-- A sum of powers with an exponent `q ≥ 1` is at most the power of the sum. -/
lemma tsum_power {ι : Type*} (u : ι → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) : ∑' i, u i ^ q ≤ (∑' i, u i) ^ q :=
  CompleteLattice.summable.tsum_le_of_sum_le fun s => (ENNReal.sum_rpow_le_rpow_sum s u hq).trans
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (by linarith))

/-- The constant of the inequality for `p = 1`. It depends only on `n` and on the constant `c` of step 3. -/
def oneConst (n : ℕ) (c : ℝ≥0∞) : ℝ≥0∞ := (weakConst n c * (4 * slope) ^ ((n : ℝ) / (n - 1))) ^ (1 / ((n : ℝ) / (n - 1)))

lemma oneConst_ne_top (n1 : (1 : ℝ) < n) (ct : c ≠ ∞) : oneConst n c ≠ ∞ := by
  have d : 0 < (n : ℝ) - 1 := by linarith
  have q0 : 0 ≤ (n : ℝ) / (n - 1) := by positivity
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by simp) ?_)) (ENNReal.rpow_ne_top_of_nonneg q0 (by finiteness)))
  exact ENNReal.rpow_ne_top_of_nonneg q0 ct

/-- Step 5. The inequality for test functions and `p = 1`: the sum over the layers. -/
lemma test_one (n1 : (1 : ℝ) < n) (c0 : c ≠ 0) (ct : c ≠ ∞) (pw : Pointwise n c)
    {f : E n → ℝ} (hf : IsTest univ f) :
    eLpNorm f (ENNReal.ofReal (n / (n - 1))) volume ≤ oneConst n c * eLpNorm (∇ f) 1 volume := by
  have d : 0 < (n : ℝ) - 1 := by linarith
  have cf := hf.smooth.continuous
  have mg : Measurable (∇ f) := (continuous_grad (hf.smooth.of_le (by simp))).measurable
  have q1 : 1 ≤ (n : ℝ) / (n - 1) := by rw [one_le_div d]; linarith
  rw [oneConst]
  have vol := fun {a : ℝ} => layer_volume n1 c0 ct pw hf (a := a)
  set q : ℝ := n / (n - 1)
  have q0 : 0 < q := by linarith
  let G (k : ℤ) := ∫⁻ x in layer f (2 ^ k), ‖∇ f x‖ₑ
  have pos (k : ℤ) : (0 : ℝ) < 2 ^ k := by positivity
  have two (k : ℤ) : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [zpow_add_one₀ two_ne_zero, mul_comm]
  have cover : Function.support (fun x => ‖f x‖ₑ ^ q) ⊆ ⋃ k : ℤ, layer f (2 * 2 ^ k) := by
    intro x hx
    have : 0 < |f x| := abs_pos.mpr fun h => hx (by simp [h, q0])
    obtain ⟨k, hk⟩ := exists_mem_Ico_zpow this one_lt_two
    refine mem_iUnion.mpr ⟨k - 1, ?_⟩
    rw [← two, sub_add_cancel]
    exact ⟨hk.1, hk.2.trans_eq (two k)⟩
  have disj : Pairwise (Function.onFun Disjoint fun k : ℤ => layer f (2 ^ k)) := by
    refine (pairwise_disjoint_on _).mpr fun j k hjk => disjoint_left.mpr fun x hj hk => ?_
    have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k := zpow_le_zpow_right₀ one_le_two hjk
    rw [two] at this
    exact absurd (hj.2.trans_le this) (not_lt.mpr hk.1)
  have piece (k : ℤ) : ∫⁻ x in layer f (2 * 2 ^ k), ‖f x‖ₑ ^ q ≤ weakConst n c * (4 * slope) ^ q * G k ^ q := by
    have b0 : ENNReal.ofReal (2 ^ k) ≠ 0 := (ENNReal.ofReal_pos.mpr (pos k)).ne'
    calc _ ≤ ∫⁻ x in layer f (2 * 2 ^ k), (4 * ENNReal.ofReal (2 ^ k)) ^ q := by
          refine setLIntegral_mono' (layer_meas cf _) fun x hx => ?_
          gcongr
          rw [← ofReal_norm, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (hx.2.le.trans_eq (by ring))
      _ ≤ (4 * ENNReal.ofReal (2 ^ k)) ^ q * (weakConst n c * (slope * G k / ENNReal.ofReal (2 ^ k)) ^ q) := by
          rw [setLIntegral_const]
          gcongr
          exact vol (pos k)
      _ = weakConst n c * ((4 * slope) * G k * (ENNReal.ofReal (2 ^ k) * (ENNReal.ofReal (2 ^ k))⁻¹)) ^ q := by
          rw [mul_left_comm, ← ENNReal.mul_rpow_of_nonneg _ _ q0.le, div_eq_mul_inv]
          congr 2; ring
      _ = _ := by
          rw [ENNReal.mul_inv_cancel b0 ENNReal.ofReal_ne_top, mul_one, ENNReal.mul_rpow_of_nonneg _ _ q0.le, mul_assoc]
  have sum : ∫⁻ x, ‖f x‖ₑ ^ q ≤ weakConst n c * (4 * slope) ^ q * eLpNorm (∇ f) 1 volume ^ q := by
    calc _ = ∫⁻ x in ⋃ k : ℤ, layer f (2 * 2 ^ k), ‖f x‖ₑ ^ q := (setLIntegral_eq_of_support_subset cover).symm
      _ ≤ ∑' k : ℤ, ∫⁻ x in layer f (2 * 2 ^ k), ‖f x‖ₑ ^ q := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℤ, weakConst n c * (4 * slope) ^ q * G k ^ q := tsum_le_tsum piece
      _ ≤ weakConst n c * (4 * slope) ^ q * (∑' k, G k) ^ q := by
          rw [ENNReal.tsum_mul_left]
          gcongr
          exact tsum_power G q1
      _ ≤ _ := by
          rw [← lintegral_iUnion (fun k => layer_meas cf _) disj, eLpNorm_one_eq_lintegral_eNorm mg.aestronglyMeasurable]
          gcongr
          exact Measure.restrict_le_self
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using q0) (by simp) cf.aestronglyMeasurable,
    ENNReal.toReal_ofReal q0.le]
  refine (ENNReal.rpow_le_rpow sum (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul _ q, mul_one_div_cancel q0.ne',
    ENNReal.rpow_one]

end Arche.Lessons.SobolevSpaces.SobolevPotentialsOne

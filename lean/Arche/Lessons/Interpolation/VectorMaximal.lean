import Arche.Lessons.Interpolation.WeightedMaximal

open MeasureTheory Measure Filter Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.VectorMaximal
open SharedB

/-- The norm in `L ^ q` of a function with values in `[0,∞]` is reached by test functions with
finite values, also if it is infinite. -/
lemma dual {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {q s : ℝ}
    (hq : q.HolderConjugate s) {h : X → ℝ≥0∞} (hh : Measurable h) {K : ℝ≥0∞}
    (H : ∀ w : X → NNReal, Measurable w → ∫⁻ x, (w x : ℝ≥0∞) ^ s ∂μ ≤ 1 →
      ∫⁻ x, h x * w x ∂μ ≤ K) :
    (∫⁻ x, h x ^ q ∂μ) ^ (1 / q) ≤ K := by
  have q0 := hq.pos
  have s0 := hq.symm.pos
  have q1 : 0 < q - 1 := by linarith [hq.lt]
  let S := spanningSets μ
  let v := fun (k : ℕ) => (S k).indicator fun x => min (h x) k
  have mv (k : ℕ) : Measurable (v k) :=
    (hh.min measurable_const).indicator (measurableSet_spanningSets μ k)
  have vh (k : ℕ) (x : X) : v k x ≤ h x :=
    indicator_apply_le' (fun _ => min_le_left _ _) fun _ => zero_le
  have vk (k : ℕ) (x : X) : v k x ≤ (S k).indicator (fun _ => (k : ℝ≥0∞)) x := by
    by_cases hx : x ∈ S k
    · simp only [v, indicator_of_mem hx]; exact min_le_right _ _
    · simp only [v, indicator_of_notMem hx]; exact le_rfl
  have vt (k : ℕ) (x : X) : v k x ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) ((vk k x).trans ?_)
    exact indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le
  have mono : Monotone v := by
    intro a b hab x
    refine (indicator_le_indicator_of_subset (monotone_spanningSets μ hab)
      (fun _ => zero_le) x).trans (indicator_le_indicator ?_)
    gcongr
  have sup (x : X) : h x ^ q = ⨆ k, v k x ^ q := by
    refine le_antisymm (le_of_forall_lt fun c hc => ?_)
      (iSup_le fun k => ENNReal.rpow_le_rpow (vh k x) q0.le)
    have hc' : c ^ (1 / q) < h x := by
      rw [one_div]; exact (ENNReal.rpow_inv_lt_iff q0).mpr hc
    obtain ⟨b, hb⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hc')
    obtain ⟨a, ha⟩ := mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ mem_univ x)
    refine lt_iSup_iff.mpr ⟨max a b, ?_⟩
    have mem : x ∈ S (max a b) := monotone_spanningSets μ (le_max_left a b) ha
    rw [← ENNReal.rpow_inv_lt_iff q0, ← one_div]
    simp only [v, indicator_of_mem mem]
    exact lt_min hc' (hb.trans_le (by exact_mod_cast le_max_right a b))
  have step (k : ℕ) : ∫⁻ x, v k x ^ q ∂μ ≤ K ^ q := by
    set I := ∫⁻ x, v k x ^ q ∂μ with hI
    have It : I ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x => ENNReal.rpow_le_rpow (vk k x) q0.le)
      have e (x : X) : (S k).indicator (fun _ => (k : ℝ≥0∞)) x ^ q =
          (S k).indicator (fun _ => (k : ℝ≥0∞) ^ q) x := by
        by_cases hx : x ∈ S k
        · simp only [indicator_of_mem hx]
        · simp only [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos q0]
      simp only [e]
      rw [lintegral_indicator_const (measurableSet_spanningSets μ k)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg q0.le (ENNReal.natCast_ne_top k))
        (measure_spanningSets_lt_top μ k).ne
    by_cases I0 : I = 0
    · rw [I0]; exact zero_le
    let c := I ^ (-(1 / s))
    have ct : c ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero I0 It
    let w := fun x => (v k x ^ (q - 1) * c).toNNReal
    have wc (x : X) : (w x : ℝ≥0∞) = v k x ^ (q - 1) * c :=
      ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg q1.le (vt k x)) ct)
    have mw : Measurable w := (((mv k).pow_const _).mul_const _).ennreal_toNNReal
    have norm : ∫⁻ x, (w x : ℝ≥0∞) ^ s ∂μ ≤ 1 := by
      have e (x : X) : (w x : ℝ≥0∞) ^ s = v k x ^ q * I⁻¹ := by
        rw [wc, ENNReal.mul_rpow_of_nonneg _ _ s0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          hq.sub_one_mul_conj, show -(1 / s) * s = -1 by field_simp, ENNReal.rpow_neg_one]
      simp only [e]
      rw [lintegral_mul_const _ ((mv k).pow_const q), ← hI, ENNReal.mul_inv_cancel I0 It]
    have low : I ^ (1 / q) ≤ ∫⁻ x, h x * w x ∂μ := by
      calc I ^ (1 / q) = I * c := by
            conv_rhs => rw [← ENNReal.rpow_one I]
            rw [← ENNReal.rpow_add _ _ (by simpa using I0) (by simpa using It)]
            congr 1
            have := hq.inv_add_inv_eq_one
            rw [one_div, one_div]; linarith
        _ = ∫⁻ x, v k x * w x ∂μ := by
          rw [hI, ← lintegral_mul_const _ ((mv k).pow_const q)]
          refine lintegral_congr fun x => ?_
          rw [wc, ← mul_assoc]
          congr 1
          conv_rhs => enter [1]; rw [← ENNReal.rpow_one (v k x)]
          rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one q1.le]
          congr 1; ring
        _ ≤ _ := lintegral_mono fun x => mul_le_mul_left (vh k x) _
    have := low.trans (H w mw norm)
    rw [one_div] at this
    exact (ENNReal.rpow_inv_le_iff q0).mp this
  rw [one_div, ENNReal.rpow_inv_le_iff q0]
  simp only [sup]
  rw [lintegral_iSup (fun k => (mv k).pow_const q)
    fun a b hab x => ENNReal.rpow_le_rpow (mono hab x) q0.le]
  exact iSup_le step

variable {n : ℕ} {r : ℝ}

/-- Step 1. Equal exponents: the inequality for one function, summed. -/
lemma equal (hr : 1 < r) {f : ℕ → Space n → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    ∫⁻ x, ∑' j, maxi (f j) x ^ r ≤
      .ofReal (WeightedMaximal.const n r) * ∫⁻ x, ∑' j, f j x ^ r := by
  rw [lintegral_tsum fun j => ((maxi_measurable _).pow_const r).aemeasurable,
    lintegral_tsum fun j => ((hf j).pow_const r).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  simpa only [maxi_one, mul_one] using
    WeightedMaximal.strong (w := fun _ => 1) hr (hf j) measurable_const

/-- Step 2. A larger outer exponent: one test function is the weight for all `j`. -/
lemma larger (hr : 1 < r) {q s : ℝ} (hq : q.HolderConjugate s)
    {f : ℕ → Space n → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    (∫⁻ x, (∑' j, maxi (f j) x ^ r) ^ q) ^ (1 / q) ≤
      .ofReal (WeightedMaximal.const n r) * .ofReal (3 ^ n * 2 ^ s * s / (s - 1)) ^ (1 / s) *
        (∫⁻ x, (∑' j, f j x ^ r) ^ q) ^ (1 / q) := by
  have mf (j : ℕ) : Measurable fun x => f j x ^ r := (hf j).pow_const r
  have mM (j : ℕ) : Measurable fun x => maxi (f j) x ^ r := (maxi_measurable _).pow_const r
  have mg : Measurable fun x => ∑' j, f j x ^ r := Measurable.tsum mf
  refine dual hq (Measurable.tsum mM) fun w mw hw => ?_
  let W := fun x => (w x : ℝ≥0∞)
  have mW : Measurable W := mw.coe_nnreal_ennreal
  have weight : (∫⁻ x, maxi W x ^ s) ^ (1 / s) ≤
      .ofReal (3 ^ n * 2 ^ s * s / (s - 1)) ^ (1 / s) := by
    refine ENNReal.rpow_le_rpow ((maxi_strong hq.symm.lt mW).trans ?_) hq.symm.one_div_nonneg
    exact (mul_le_mul_right hw _).trans_eq (mul_one _)
  calc ∫⁻ x, (∑' j, maxi (f j) x ^ r) * w x
      = ∑' j, ∫⁻ x, maxi (f j) x ^ r * W x := by
        simp only [← ENNReal.tsum_mul_right]
        exact lintegral_tsum fun j => ((mM j).mul mW).aemeasurable
    _ ≤ ∑' j, .ofReal (WeightedMaximal.const n r) * ∫⁻ x, f j x ^ r * maxi W x :=
      tsum_le_tsum fun j => WeightedMaximal.strong hr (hf j) mW
    _ = .ofReal (WeightedMaximal.const n r) * ∫⁻ x, (∑' j, f j x ^ r) * maxi W x := by
      rw [ENNReal.tsum_mul_left]
      simp only [← ENNReal.tsum_mul_right]
      congr 1
      exact (lintegral_tsum fun j => ((mf j).mul (maxi_measurable W)).aemeasurable).symm
    _ ≤ .ofReal (WeightedMaximal.const n r) * ((∫⁻ x, (∑' j, f j x ^ r) ^ q) ^ (1 / q) *
        (∫⁻ x, maxi W x ^ s) ^ (1 / s)) := by
      gcongr
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ hq mg.aemeasurable
        (maxi_measurable W).aemeasurable
    _ ≤ .ofReal (WeightedMaximal.const n r) * ((∫⁻ x, (∑' j, f j x ^ r) ^ q) ^ (1 / q) *
        .ofReal (3 ^ n * 2 ^ s * s / (s - 1)) ^ (1 / s)) := by gcongr
    _ = _ := by ring

/-- ana.interpolation.vector-maximal.proof. The inequality of Fefferman and Stein for sequences and
`1 < r ≤ p < ∞`, with a constant chosen before the functions. -/
theorem certificate (n : ℕ) {r p : ℝ} (hr : 1 < r) (hp : r ≤ p) :
    ∃ C : NNReal, ∀ f : ℕ → Space n → ℂ, (∀ j, Measurable (f j)) →
      (∫⁻ x, ((∑' j, maxi (fun y => ‖f j y‖ₑ) x ^ r) ^ (1 / r)) ^ p) ^ (1 / p) ≤
        C * (∫⁻ x, ((∑' j, ‖f j x‖ₑ ^ r) ^ (1 / r)) ^ p) ^ (1 / p) := by
  have r0 : 0 < r := by linarith
  have p0 : 0 < p := by linarith
  suffices H : ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ f : ℕ → Space n → ℂ, (∀ j, Measurable (f j)) →
      (∫⁻ x, (∑' j, maxi (fun y => ‖f j y‖ₑ) x ^ r) ^ (p / r)) ^ (r / p) ≤
        D * (∫⁻ x, (∑' j, ‖f j x‖ₑ ^ r) ^ (p / r)) ^ (r / p) by
    obtain ⟨D, Dt, hD⟩ := H
    refine ⟨(D ^ (1 / r)).toNNReal, fun f hf => ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) Dt)]
    have := ENNReal.rpow_le_rpow (hD f hf) (by positivity : 0 ≤ 1 / r)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, show r / p * (1 / r) = 1 / p by field_simp] at this
    simpa only [← ENNReal.rpow_mul, one_div_mul_eq_div] using this
  rcases hp.eq_or_lt with rfl | lt
  · refine ⟨.ofReal (WeightedMaximal.const n r), ENNReal.ofReal_ne_top, fun f hf => ?_⟩
    simpa only [div_self r0.ne', ENNReal.rpow_one] using equal hr fun j => (hf j).eNorm
  · have q1 : 1 < p / r := (one_lt_div r0).mpr lt
    have hq := Real.HolderConjugate.conjExponent q1
    refine ⟨.ofReal (WeightedMaximal.const n r) * .ofReal (3 ^ n * 2 ^ (p / r).conjExponent *
      (p / r).conjExponent / ((p / r).conjExponent - 1)) ^ (1 / (p / r).conjExponent),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq.symm.one_div_nonneg ENNReal.ofReal_ne_top), fun f hf => ?_⟩
    simpa only [one_div_div] using larger hr hq fun j => (hf j).eNorm

end Arche.Lessons.Interpolation.VectorMaximal


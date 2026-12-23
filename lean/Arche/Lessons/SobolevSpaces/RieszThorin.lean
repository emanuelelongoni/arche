import Arche.Lessons.Conformal.ThreeLines

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace Arche.Lessons.SobolevSpaces.RieszThorin

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-! ### Step 1: test the image with simple functions -/

/-- The integer part of `(k+1) x`, taken towards zero. -/
def cut (k : ℕ) (x : ℝ) : ℤ := if 0 ≤ x then ⌊(k + 1) * x⌋ else -⌊(k + 1) * -x⌋

lemma cut_spec (k : ℕ) (x : ℝ) :
    |(cut k x : ℝ) / (k + 1)| ≤ |x| ∧ |(cut k x : ℝ) / (k + 1) - x| ≤ 1 / (k + 1) := by
  have hk : (0:ℝ) < k + 1 := by positivity
  have pos {y : ℝ} (hy : 0 ≤ y) : 0 ≤ (⌊(k + 1) * y⌋ : ℝ) / (k + 1) ∧
      (⌊(k + 1) * y⌋ : ℝ) / (k + 1) ≤ y ∧ y - 1 / (k + 1) ≤ (⌊(k + 1) * y⌋ : ℝ) / (k + 1) := by
    have h1 := Int.floor_le ((k + 1) * y)
    have h2 := (Int.sub_one_lt_floor ((k + 1) * y)).le
    have h3 : (0:ℝ) ≤ ⌊(k + 1) * y⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
    refine ⟨by positivity, by rw [div_le_iff₀ hk]; linarith, ?_⟩
    rw [le_div_iff₀ hk, sub_mul, one_div_mul_cancel hk.ne']; linarith
  unfold cut
  split_ifs with h
  · obtain ⟨a, b, c⟩ := pos h
    rw [abs_of_nonneg a, abs_of_nonneg h, abs_le]
    exact ⟨b, by linarith, by have : (0:ℝ) < 1 / (k+1) := by positivity
                              linarith⟩
  · push Not at h
    obtain ⟨a, b, c⟩ := pos (neg_nonneg.mpr h.le)
    push_cast
    rw [neg_div, abs_neg, abs_of_nonneg a, abs_of_neg h, abs_le]
    exact ⟨b, by have : (0:ℝ) < 1 / (k+1) := by positivity
                 linarith, by linarith⟩

lemma cut_measurable (k : ℕ) : Measurable (cut k) :=
  Measurable.ite measurableSet_Ici (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop)).neg

/-- A complex number is rounded towards zero, so its absolute value does not increase. -/
def tr (k : ℕ) (z : ℂ) : ℂ := ⟨cut k z.re / (k + 1), cut k z.im / (k + 1)⟩

lemma tr_norm (k : ℕ) (z : ℂ) : ‖tr k z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  exact add_le_add (by simpa only [sq] using! sq_le_sq.mpr (cut_spec k z.re).1)
    (by simpa only [sq] using! sq_le_sq.mpr (cut_spec k z.im).1)

lemma tr_tendsto (z : ℂ) : Tendsto (fun k => tr k z) atTop (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  rw [mul_zero] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) lim
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have := add_le_add (cut_spec k z.re).2 (cut_spec k z.im).2
  simp only [Complex.sub_re, Complex.sub_im, tr]
  linarith

lemma tr_measurable (k : ℕ) : Measurable (tr k) := by
  have : tr k = fun z => (((cut k z.re : ℝ) / (k + 1) : ℝ) : ℂ) +
      (((cut k z.im : ℝ) / (k + 1) : ℝ) : ℂ) * Complex.I := by
    ext z; exact (Complex.mk_eq_add_mul_I _ _)
  rw [this]
  have c : Measurable fun m : ℤ => (m : ℝ) := measurable_from_top
  have r := c.comp ((cut_measurable k).comp Complex.measurable_re)
  have i := c.comp ((cut_measurable k).comp Complex.measurable_im)
  exact (Complex.measurable_ofReal.comp (r.div_const _)).add
    ((Complex.measurable_ofReal.comp (i.div_const _)).mul_const _)

/-- A bounded measurable function, rounded towards zero, has finitely many values. -/
def rounded (k : ℕ) {φ : β → ℂ} (hφ : Measurable φ) {R : ℝ} (hR : ∀ x, ‖φ x‖ ≤ R) :
    SimpleFunc β ℂ where
  toFun x := tr k (φ x)
  measurableSet_fiber' y := ((tr_measurable k).comp hφ) (measurableSet_singleton y)
  finite_range' := by
    let N : ℤ := ⌈(k + 1) * R⌉
    refine ((finite_Icc (-N) N).image2 (fun a b : ℤ => (⟨a / (k + 1), b / (k + 1)⟩ : ℂ))
      (finite_Icc (-N) N)).subset ?_
    have key {y : ℝ} (hy : |y| ≤ R) : cut k y ∈ Icc (-N) N := by
      have h := (cut_spec k y).1.trans hy
      have hk : (0:ℝ) < k + 1 := by positivity
      rw [abs_div, abs_of_pos hk, div_le_iff₀ hk] at h
      have : |(cut k y : ℝ)| ≤ N := (h.trans_eq (mul_comm _ _)).trans (Int.le_ceil _)
      have := abs_le.mp this
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨_, key ((Complex.abs_re_le_norm _).trans (hR x)), _,
      key ((Complex.abs_im_le_norm _).trans (hR x)), rfl⟩

/-- Step 1: the bound for simple functions holds for all bounded functions that are zero
outside of a set of finite measure. -/
lemma test_bounded {G : β → ℂ} {q' : ℝ≥0∞} {K : ℝ}
    (H : ∀ h : SimpleFunc β ℂ, h.FinMeasSupp ν → eLpNorm h q' ν ≤ 1 → ‖∫ x, G x * h x ∂ν‖ ≤ K)
    {φ : β → ℂ} (hφ : Measurable φ) {R : ℝ} (hR : ∀ x, ‖φ x‖ ≤ R) {E : Set β}
    (hE : ν E < ∞) (h0 : ∀ x ∉ E, φ x = 0) (hG : IntegrableOn G E ν)
    (h1 : eLpNorm φ q' ν ≤ 1) : ‖∫ x, G x * φ x ∂ν‖ ≤ K := by
  have t0 (k : ℕ) : tr k 0 = 0 := by simpa using tr_norm k 0
  have e (u : β → ℂ) (hu : ∀ x ∉ E, u x = 0) : ∫ x, G x * u x ∂ν = ∫ x in E, G x * u x ∂ν :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hu x hx, mul_zero]).symm
  have lim : Tendsto (fun k => ∫ x, G x * rounded k hφ hR x ∂ν) atTop (𝓝 (∫ x, G x * φ x ∂ν)) := by
    rw [e φ h0]
    simp only [fun k => e (rounded k hφ hR) fun x hx => by
      change tr k (φ x) = 0; rw [h0 x hx, t0]]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖G x‖ * R)
      (fun k => hG.aestronglyMeasurable.mul (rounded k hφ hR).aestronglyMeasurable)
      (hG.norm.mul_const R) (fun k => .of_forall fun x => ?_)
      (.of_forall fun x => (tr_tendsto (φ x)).const_mul (G x))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((tr_norm k _).trans (hR x)) (norm_nonneg _)
  refine le_of_tendsto' lim.norm fun k => H _ ?_ ?_
  · refine lt_of_le_of_lt (measure_mono fun x hx => ?_) hE
    by_contra h
    exact hx (by change tr k (φ x) = 0; rw [h0 x h, t0])
  · exact (eLpNorm_mono (rounded k hφ hR).aestronglyMeasurable fun x => tr_norm k _).trans h1

/-- Step 1 on a set of finite measure where the function is bounded, for a finite exponent. -/
lemma test_on {G : β → ℂ} (hGm : Measurable G) {q q' : ℝ≥0∞} [hq : ENNReal.HolderConjugate q q']
    (hqt : q ≠ ∞) {K : ℝ} (hK : 0 ≤ K)
    (H : ∀ h : SimpleFunc β ℂ, h.FinMeasSupp ν → eLpNorm h q' ν ≤ 1 → ‖∫ x, G x * h x ∂ν‖ ≤ K)
    {E : Set β} (hE : ν E < ∞) (hEm : MeasurableSet E) {R : ℝ} (hR : ∀ x ∈ E, ‖G x‖ ≤ R) :
    ∫⁻ x in E, ‖G x‖ₑ ^ q.toReal ∂ν ≤ ENNReal.ofReal K ^ q.toReal := by
  set s := q.toReal
  have hs1 : 1 ≤ s := by
    have := ENNReal.toReal_mono hqt (ENNReal.HolderConjugate.one_le q q')
    simpa using this
  have hs : 0 < s := by linarith
  have : IsFiniteMeasure (ν.restrict E) := ⟨by simpa using hE⟩
  have bd (x) (hx : x ∈ E) : ‖G x‖ ^ s ≤ |R| ^ s :=
    Real.rpow_le_rpow (norm_nonneg _) ((hR x hx).trans (le_abs_self R)) hs.le
  have ig : IntegrableOn (fun x => ‖G x‖ ^ s) E ν :=
    Integrable.of_bound (hGm.norm.pow_const s).aestronglyMeasurable (|R| ^ s)
      ((ae_restrict_mem hEm).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact bd x hx)
  have iG : IntegrableOn G E ν := Integrable.of_bound hGm.aestronglyMeasurable R
    ((ae_restrict_mem hEm).mono hR)
  set I := ∫ x in E, ‖G x‖ ^ s ∂ν
  have eI : ∫⁻ x in E, ‖G x‖ₑ ^ s ∂ν = ENNReal.ofReal I := by
    rw [ofReal_integral_eq_lintegral_ofReal ig (.of_forall fun x => by positivity)]
    simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le]
  rw [eI, ENNReal.ofReal_rpow_of_nonneg hK hs.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have I0 : 0 ≤ I := integral_nonneg fun _ => by positivity
  rcases I0.eq_or_lt with h | hI
  · rw [← h]; positivity
  -- the test function
  let c : ℝ := I ^ (1 / s - 1)
  let φ : β → ℂ := E.indicator fun x => conj (G x) * ((‖G x‖ ^ (s - 2) * c : ℝ) : ℂ)
  have nφ (x) (hx : x ∈ E) : ‖φ x‖ = (if G x = 0 then 0 else ‖G x‖ ^ (s - 1)) * c := by
    have c0 : 0 ≤ c := by positivity
    simp only [φ, indicator_of_mem hx, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg c0]
    split_ifs with h
    · simp [h]
    · have : 0 < ‖G x‖ := norm_pos_iff.mpr h
      rw [show s - 1 = s - 2 + 1 by ring, Real.rpow_add_one this.ne']; ring
  have mφ : Measurable φ := Measurable.indicator (by fun_prop) hEm
  have out (x) (hx : x ∉ E) : φ x = 0 := indicator_of_notMem hx _
  have rb (x) : ‖φ x‖ ≤ |R| ^ (s - 1) * c := by
    by_cases hx : x ∈ E
    · rw [nφ x hx]
      gcongr
      split_ifs
      · positivity
      · exact Real.rpow_le_rpow (norm_nonneg _) ((hR x hx).trans (le_abs_self R)) (by linarith)
    · rw [out x hx, norm_zero]; positivity
  have n1 : eLpNorm φ q' ν ≤ 1 := by
    rcases eq_or_ne q' ∞ with h | h
    · have hq1 : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one q' q).mp h
      have s1 : s = 1 := by simp [s, hq1]
      rw [h, eLpNorm_exponent_top mφ.aestronglyMeasurable]
      refine (eLpNormEssSup_le_of_ae_bound (C := 1) (.of_forall fun x => ?_)).trans_eq (by simp)
      by_cases hx : x ∈ E
      · rw [nφ x hx]; simp only [c, s1]; split_ifs <;> simp
      · rw [out x hx, norm_zero]; exact zero_le_one
    · have q0 : q' ≠ 0 := ENNReal.HolderConjugate.ne_zero q' q
      have r0 : 0 < q'.toReal := ENNReal.toReal_pos q0 h
      have rel : s⁻¹ + q'.toReal⁻¹ = 1 := by
        have := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one q q')
        rwa [ENNReal.toReal_add (by simp [ENNReal.HolderConjugate.ne_zero q q']) (by simp [q0]),
          ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
      set w := q'.toReal
      have rel2 : (s - 1) * w = s := by field_simp at rel; linarith
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal q0 h mφ.aestronglyMeasurable]
      refine ENNReal.rpow_le_one ?_ (by positivity)
      change ∫⁻ x, ‖φ x‖ₑ ^ w ∂ν ≤ 1
      have : ∀ x, ‖φ x‖ₑ ^ w = E.indicator (fun x => ENNReal.ofReal (‖G x‖ ^ s * I⁻¹)) x := fun x => by
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) r0.le,
            nφ x hx]
          congr 1
          rw [Real.mul_rpow (by split_ifs <;> positivity) (by positivity), ← Real.rpow_mul I0]
          congr 1
          · split_ifs with h
            · rw [h, norm_zero, Real.zero_rpow r0.ne', Real.zero_rpow hs.ne']
            · rw [← Real.rpow_mul (norm_nonneg _), rel2]
          · rw [show (1 / s - 1) * w = -1 by field_simp at rel ⊢; linarith, Real.rpow_neg_one]
        · rw [indicator_of_notMem hx, out x hx, eNorm_zero, ENNReal.zero_rpow_of_pos r0]
      simp only [this]
      rw [lintegral_indicator hEm, ← ofReal_integral_eq_lintegral_ofReal (ig.mul_const _)
        (.of_forall fun x => by positivity), integral_mul_const, mul_inv_cancel₀ hI.ne',
        ENNReal.ofReal_one]
  have key := test_bounded H mφ rb hE out iG n1
  have val : ∫ x, G x * φ x ∂ν = ((I * c : ℝ) : ℂ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := E) fun x hx => by
      rw [out x hx, mul_zero], ← integral_mul_const, ← integral_complex_ofReal]
    refine setIntegral_congr_fun hEm fun x hx => ?_
    simp only [φ, indicator_of_mem hx]
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    congr 1
    rcases (norm_nonneg (G x)).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hs.ne']; simp
    · rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add h]; congr 2; push_cast; ring
  rw [val, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at key
  have : I * c = I ^ (1 / s) := by
    simp only [c]; rw [← Real.rpow_one_add' I0 (by simp [hs.ne'])]; congr 1; ring
  rw [this] at key
  calc I = (I ^ (1 / s)) ^ s := by rw [← Real.rpow_mul I0, one_div_mul_cancel hs.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) key hs.le

/-- Step 1. The hypothesis that `G` is integrable over sets of finite measure makes the
integrals exist. -/
lemma test_image [SigmaFinite ν] {G : β → ℂ} (hG : AEStronglyMeasurable G ν) {q q' : ℝ≥0∞}
    [hq : ENNReal.HolderConjugate q q'] {K : ℝ} (hK : 0 ≤ K)
    (hi : ∀ E, MeasurableSet E → ν E < ∞ → IntegrableOn G E ν)
    (H : ∀ h : SimpleFunc β ℂ, h.FinMeasSupp ν → eLpNorm h q' ν ≤ 1 → ‖∫ x, G x * h x ∂ν‖ ≤ K) :
    eLpNorm G q ν ≤ ENNReal.ofReal K := by
  -- we may take a measurable function
  wlog hGm : StronglyMeasurable G generalizing G
  · rw [eLpNorm_congr_ae hG.ae_eq_mk]
    refine this hG.stronglyMeasurable_mk.aestronglyMeasurable
      (fun E h h' => (hi E h h').congr (ae_restrict_of_ae hG.ae_eq_mk)) (fun h h1 h2 => ?_)
      hG.stronglyMeasurable_mk
    rw [← integral_congr_ae (f := fun x => G x * h x)
      (hG.ae_eq_mk.mono fun x hx => by simp only [hx])]
    exact H h h1 h2
  have hGm := hGm.measurable
  rcases eq_or_ne q ∞ with rfl | hqt
  · -- the exponent infinity
    have hq1 : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q').mp rfl
    subst hq1
    rw [eLpNorm_exponent_top hG]
    refine eLpNormEssSup_le_of_ae_bound ?_
    have key (n m : ℕ) : ν ({x | K + 1 / (m + 1) < ‖G x‖} ∩ spanningSets ν n) = 0 := by
      set E := {x | K + 1 / (m + 1) < ‖G x‖} ∩ spanningSets ν n
      have hEm : MeasurableSet E :=
        (measurableSet_lt measurable_const hGm.norm).inter (measurableSet_spanningSets ν n)
      have hE : ν E < ∞ := (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)
      by_contra h0
      have hc : 0 < K + 1 / ((m:ℝ) + 1) := by positivity
      have v : 0 < ν.real E := ENNReal.toReal_pos h0 hE.ne
      let φ : β → ℂ := E.indicator fun x => conj (G x) * ((‖G x‖⁻¹ * (ν.real E)⁻¹ : ℝ) : ℂ)
      have nφ (x) (hx : x ∈ E) : ‖φ x‖ = (ν.real E)⁻¹ := by
        have : 0 < ‖G x‖ := hc.trans hx.1
        simp only [φ, indicator_of_mem hx, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; field_simp
      have out (x) (hx : x ∉ E) : φ x = 0 := indicator_of_notMem hx _
      have mφ : Measurable φ := Measurable.indicator (by fun_prop) hEm
      have b := test_bounded H mφ (R := (ν.real E)⁻¹) (fun x => by
        by_cases hx : x ∈ E
        · exact (nφ x hx).le
        · rw [out x hx, norm_zero]; positivity) hE out (hi E hEm hE) (by
        rw [eLpNorm_one_eq_lintegral_eNorm mφ.aestronglyMeasurable]
        have : ∀ x, ‖φ x‖ₑ = E.indicator (fun _ => ENNReal.ofReal (ν.real E)⁻¹) x := fun x => by
          by_cases hx : x ∈ E
          · rw [indicator_of_mem hx, ← ofReal_norm, nφ x hx]
          · rw [indicator_of_notMem hx, out x hx, eNorm_zero]
        simp only [this]
        rw [lintegral_indicator_const hEm, ← ENNReal.ofReal_toReal hE.ne,
          ← ENNReal.ofReal_mul (by positivity)]
        refine (ENNReal.ofReal_le_ofReal (inv_mul_cancel₀ v.ne').le).trans_eq (by simp))
      have val : ∫ x, G x * φ x ∂ν = ((∫ x in E, ‖G x‖ * (ν.real E)⁻¹ ∂ν : ℝ) : ℂ) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := E) fun x hx => by
          rw [out x hx, mul_zero], ← integral_complex_ofReal]
        refine setIntegral_congr_fun hEm fun x hx => ?_
        have : 0 < ‖G x‖ := hc.trans hx.1
        simp only [φ, indicator_of_mem hx]
        rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
        congr 1; field_simp
      rw [val, Complex.norm_real, integral_mul_const, Real.norm_eq_abs] at b
      have b := (le_abs_self _).trans b
      have low : (K + 1 / (m + 1)) * ν.real E ≤ ∫ x in E, ‖G x‖ ∂ν := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono_on (integrableOn_const hE.ne) (hi E hEm hE).norm hEm fun x hx => hx.1.le
      rw [← div_eq_mul_inv, div_le_iff₀ v] at b
      have : (K + 1 / (m + 1)) ≤ K := le_of_mul_le_mul_right (low.trans b) v
      have : (0:ℝ) < 1 / (m + 1) := by positivity
      linarith
    have key' : ∀ᵐ x ∂ν, ∀ n m : ℕ, x ∉ {x | K + 1 / (m + 1) < ‖G x‖} ∩ spanningSets ν n :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => measure_eq_zero_iff_ae_notMem.mp (key n m)
    filter_upwards [key'] with x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp ((iUnion_spanningSets ν).symm ▸ mem_univ x : x ∈ ⋃ n, spanningSets ν n)
    have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add K
    rw [add_zero] at lim
    exact ge_of_tendsto' lim fun m => not_lt.mp fun h => hx n m ⟨h, hn⟩
  · -- a finite exponent
    have hs : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q q') hqt
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.HolderConjugate.ne_zero q q') hqt hG]
    refine (ENNReal.rpow_le_rpow (z := 1 / q.toReal) (y := ENNReal.ofReal K ^ q.toReal) ?_
      (by positivity)).trans_eq (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one])
    let E : ℕ → Set β := fun n => {x | ‖G x‖ ≤ n} ∩ spanningSets ν n
    have mE : Monotone E := fun n m h => inter_subset_inter
      (fun x (hx : ‖G x‖ ≤ n) => hx.trans (Nat.cast_le.mpr h)) (monotone_spanningSets ν h)
    have uE : ⋃ n, E n = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨n, hn⟩ := mem_iUnion.mp ((iUnion_spanningSets ν).symm ▸ mem_univ x : x ∈ ⋃ n, spanningSets ν n)
      obtain ⟨m, hm⟩ := exists_nat_ge ‖G x‖
      exact mem_iUnion.mpr ⟨max n m, hm.trans (Nat.cast_le.mpr (le_max_right _ _)),
        monotone_spanningSets ν (le_max_left _ _) hn⟩
    rw [← setLIntegral_univ, ← uE, setLIntegral_iUnion_of_directed _ mE.directed_le]
    refine iSup_le fun n => ?_
    exact test_on hGm hqt hK H
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n))
      ((measurableSet_le hGm.norm measurable_const).inter (measurableSet_spanningSets ν n))
      fun x hx => hx.1

/-! ### Step 2: a function on a strip -/

/-- `|w| ^ ((1 - z) a₀ + z a₁)` times the unimodular factor `w / |w|`, and `0` for `w = 0`. -/
def pw (a₀ a₁ : ℝ) (z w : ℂ) : ℂ :=
  if w = 0 then 0 else ((‖w‖ : ℝ) : ℂ) ^ ((1 - z) * a₀ + z * a₁) * (w / (‖w‖ : ℝ))

lemma pw_norm (a₀ a₁ : ℝ) (z w : ℂ) :
    ‖pw a₀ a₁ z w‖ = if w = 0 then 0 else ‖w‖ ^ ((1 - z.re) * a₀ + z.re * a₁) := by
  unfold pw
  split_ifs with h
  · exact norm_zero
  · have : 0 < ‖w‖ := norm_pos_iff.mpr h
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos this, norm_div, Complex.norm_real, norm_norm,
      div_self this.ne', mul_one]
    simp

lemma pw_differentiable (a₀ a₁ : ℝ) (w : ℂ) : Differentiable ℂ fun z => pw a₀ a₁ z w := by
  unfold pw
  split_ifs with h
  · exact differentiable_const _
  · refine Differentiable.mul_const (Differentiable.const_cpow (by fun_prop) (.inl ?_)) _
    exact_mod_cast (norm_pos_iff.mpr h).ne'

/-- At the point `θ` the family gives the function itself. -/
lemma pw_mid {a₀ a₁ θ : ℝ} (h : (1 - θ) * a₀ + θ * a₁ = 1) (w : ℂ) : pw a₀ a₁ θ w = w := by
  unfold pw
  split_ifs with h0
  · exact h0.symm
  · have : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h0).ne'
    rw [show (1 - (θ : ℂ)) * a₀ + θ * a₁ = 1 by exact_mod_cast h, Complex.cpow_one]
    field_simp

lemma map_same (u : SimpleFunc α ℂ) {φ : ℂ → ℂ} (hφ : ∀ w, φ w = w) : u.map φ = u := by
  ext x; exact hφ _

/-- The set where a simple function has the value `w ≠ 0`, as a simple function. -/
def piece (f : SimpleFunc α ℂ) (w : ℂ) : SimpleFunc α ℂ :=
  f.map fun u => open scoped Classical in if u = w ∧ u ≠ 0 then 1 else 0

lemma piece_fin {f : SimpleFunc α ℂ} (hf : f.FinMeasSupp μ) (w : ℂ) : (piece f w).FinMeasSupp μ :=
  hf.map (by simp)

lemma sum_eval {ι : Type*} (S : Finset ι) (s : ι → SimpleFunc α ℂ) (x : α) :
    (∑ i ∈ S, s i) x = ∑ i ∈ S, s i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, _root_.add_apply, ih]

/-- A simple function is a finite sum over its values. -/
lemma expand (f : SimpleFunc α ℂ) {φ : ℂ → ℂ} (h0 : φ 0 = 0) :
    f.map φ = ∑ w ∈ f.range, φ w • piece f w := by
  ext x
  rw [sum_eval]
  simp only [SimpleFunc.map_apply, _root_.smul_apply, piece, smul_eq_mul]
  rw [Finset.sum_eq_single (f x)]
  · by_cases h : f x = 0 <;> simp [h, h0]
  · intro w _ hw
    simp [Ne.symm hw]
  · intro h; exact absurd (SimpleFunc.mem_range_self f x) h

/-- `T` is a linear map on the functions with finitely many values that are zero outside of
a set of finite measure; the equations hold almost everywhere. -/
structure IsLinear (μ : Measure α) (ν : Measure β) (T : SimpleFunc α ℂ → β → ℂ) : Prop where
  add : ∀ f g : SimpleFunc α ℂ, f.FinMeasSupp μ → g.FinMeasSupp μ → T (f + g) =ᵐ[ν] T f + T g
  smul : ∀ (c : ℂ) (f : SimpleFunc α ℂ), f.FinMeasSupp μ → T (c • f) =ᵐ[ν] c • T f

lemma smul_fin {f : SimpleFunc α ℂ} (hf : f.FinMeasSupp μ) (c : ℂ) : (c • f).FinMeasSupp μ :=
  hf.map (g := fun u => c • u) (smul_zero c)

lemma IsLinear.sum {T : SimpleFunc α ℂ → β → ℂ} (hT : IsLinear μ ν T) {ι : Type*} (S : Finset ι)
    (c : ι → ℂ) {s : ι → SimpleFunc α ℂ} (hs : ∀ i, (s i).FinMeasSupp μ) :
    (∑ i ∈ S, c i • s i).FinMeasSupp μ ∧
      T (∑ i ∈ S, c i • s i) =ᵐ[ν] fun x => ∑ i ∈ S, c i * T (s i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have z : (0 : SimpleFunc α ℂ).FinMeasSupp μ := by
      simp [SimpleFunc.finMeasSupp_iff_support]
    refine ⟨by simpa using z, ?_⟩
    have := hT.smul 0 0 z
    rw [zero_smul] at this
    simp only [Finset.sum_empty]
    filter_upwards [this] with x hx
    rw [hx]; simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    refine ⟨(smul_fin (hs i) _).add ih.1, ?_⟩
    filter_upwards [hT.add _ _ (smul_fin (hs i) (c i)) ih.1, hT.smul (c i) (s i) (hs i), ih.2]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert hi]; rfl

/-- The function on the strip, as a finite sum. -/
def onStrip (T : SimpleFunc α ℂ → β → ℂ) (ν : Measure β) (a₀ a₁ b₀ b₁ : ℝ) (f : SimpleFunc α ℂ)
    (h : SimpleFunc β ℂ) (z : ℂ) : ℂ :=
  ∑ w ∈ f.range, ∑ v ∈ h.range, pw a₀ a₁ z w * pw b₀ b₁ z v * ∫ x, T (piece f w) x * piece h v x ∂ν

lemma onStrip_differentiable (T : SimpleFunc α ℂ → β → ℂ) (a₀ a₁ b₀ b₁ : ℝ) (f : SimpleFunc α ℂ)
    (h : SimpleFunc β ℂ) : Differentiable ℂ (onStrip T ν a₀ a₁ b₀ b₁ f h) := by
  refine Differentiable.fun_sum fun w _ => Differentiable.fun_sum fun v _ => ?_
  exact ((pw_differentiable a₀ a₁ w).mul (pw_differentiable b₀ b₁ v)).mul_const _

/-- Step 2: the function is bounded on the strip, as the absolute values of the terms depend
only on the real part. -/
lemma onStrip_bounded (T : SimpleFunc α ℂ → β → ℂ) (a₀ a₁ b₀ b₁ : ℝ) (f : SimpleFunc α ℂ)
    (h : SimpleFunc β ℂ) :
    ∃ B, ∀ z ∈ Conformal.ThreeLines.S, ‖onStrip T ν a₀ a₁ b₀ b₁ f h z‖ ≤ B := by
  let b : ℝ → ℝ := fun t => ∑ w ∈ f.range, ∑ v ∈ h.range,
    ‖pw a₀ a₁ t w‖ * ‖pw b₀ b₁ t v‖ * ‖∫ x, T (piece f w) x * piece h v x ∂ν‖
  have cb : Continuous b := by
    refine continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun v _ => ?_
    exact ((((pw_differentiable a₀ a₁ w).continuous.comp Complex.continuous_ofReal).norm).mul
      (((pw_differentiable b₀ b₁ v).continuous.comp Complex.continuous_ofReal).norm)).mul_const _
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (cb.continuousOn (s := Icc 0 1))
  refine ⟨B, fun z hz => ?_⟩
  refine le_trans ?_ ((le_abs_self _).trans (hB z.re ⟨hz.1, hz.2⟩))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun v _ => ?_))
  rw [norm_mul, norm_mul, pw_norm, pw_norm, pw_norm, pw_norm]
  simp

lemma fin_memLp {f : SimpleFunc α ℂ} (hf : f.FinMeasSupp μ) (p : ℝ≥0∞) : MemLp f p μ :=
  SimpleFunc.memLp_of_finite_measure_preimage p (SimpleFunc.finMeasSupp_iff.mp hf)

/-- Step 2: the finite sum is the integral of `T f_z` against `h_z`. -/
lemma onStrip_eq {T : SimpleFunc α ℂ → β → ℂ} (hT : IsLinear μ ν T) {q q' : ℝ≥0∞}
    [ENNReal.HolderConjugate q q'] (hq : ∀ f : SimpleFunc α ℂ, f.FinMeasSupp μ → MemLp (T f) q ν)
    (a₀ a₁ b₀ b₁ : ℝ) {f : SimpleFunc α ℂ} (hf : f.FinMeasSupp μ)
    {h : SimpleFunc β ℂ} (hh : h.FinMeasSupp ν) (z : ℂ) :
    onStrip T ν a₀ a₁ b₀ b₁ f h z =
      ∫ x, T (f.map (pw a₀ a₁ z)) x * h.map (pw b₀ b₁ z) x ∂ν := by
  have i (w v) : Integrable (fun x => T (piece f w) x * piece h v x) ν :=
    (hq _ (piece_fin hf w)).integrable_mul (fin_memLp (piece_fin hh v) q')
  have e : (fun x => T (f.map (pw a₀ a₁ z)) x * h.map (pw b₀ b₁ z) x) =ᵐ[ν] fun x =>
      ∑ w ∈ f.range, ∑ v ∈ h.range, pw a₀ a₁ z w * pw b₀ b₁ z v * (T (piece f w) x * piece h v x) := by
    rw [expand f (φ := pw a₀ a₁ z) (by simp [pw]), expand h (φ := pw b₀ b₁ z) (by simp [pw])]
    filter_upwards [(hT.sum f.range (pw a₀ a₁ z) (piece_fin hf)).2] with x hx
    rw [hx, sum_eval, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    rw [_root_.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae e, integral_finsetSum _ fun w _ => integrable_finsetSum _ fun v _ =>
    (i w v).const_mul _]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_finsetSum _ fun v _ => (i w v).const_mul _]
  exact Finset.sum_congr rfl fun v _ => (integral_const_mul _ _).symm

/-! ### Step 3: the borders -/

/-- The exponent `a` that takes the norm for `p` to the norm for `r`: `p / r` for finite `p`,
and `1` for `p = r = ∞`. -/
def Side (p r : ℝ≥0∞) (a : ℝ) : Prop :=
  (p ≠ ∞ ∧ a = p.toReal * r⁻¹.toReal) ∨ (p = ∞ ∧ r = ∞ ∧ a = 1)

lemma side_norm {f g : SimpleFunc α ℂ} {p r : ℝ≥0∞} (hp : p ≠ 0) (hr : r ≠ 0) {a : ℝ}
    (ha : Side p r a) (hg : ∀ x, ‖g x‖ = if f x = 0 then 0 else ‖f x‖ ^ a)
    (hf : eLpNorm f p μ ≤ 1) : eLpNorm g r μ ≤ 1 := by
  rcases ha with ⟨hpt, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have p0 := ENNReal.toReal_pos hp hpt
    rcases eq_or_ne r ∞ with rfl | hrt
    · rw [eLpNorm_exponent_top g.aestronglyMeasurable]
      refine (eLpNormEssSup_le_of_ae_bound (C := 1) (.of_forall fun x => ?_)).trans_eq (by simp)
      rw [hg]; split_ifs <;> simp
    · have r0 := ENNReal.toReal_pos hr hrt
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr hrt g.aestronglyMeasurable]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hpt f.aestronglyMeasurable] at hf
      refine ENNReal.rpow_le_one ?_ (by positivity)
      have h1 := ENNReal.rpow_le_one hf p0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel p0.ne', ENNReal.rpow_one] at h1
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h1
      rw [← ofReal_norm, ← ofReal_norm, hg, ENNReal.ofReal_rpow_of_nonneg (by split_ifs <;> positivity) r0.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p0.le]
      congr 1
      split_ifs with h
      · rw [h, norm_zero, Real.zero_rpow r0.ne', Real.zero_rpow p0.ne']
      · rw [← Real.rpow_mul (norm_nonneg _), ENNReal.toReal_inv, mul_assoc, inv_mul_cancel₀ r0.ne',
          mul_one]
  · refine le_trans (le_of_eq (eLpNorm_congr_norm_ae g.aestronglyMeasurable f.aestronglyMeasurable
      (.of_forall fun x => ?_))) hf
    rw [hg]; split_ifs with h <;> simp [h]

/-- The exponents on the two borders. -/
lemma exponents {p p₀ p₁ : ℝ≥0∞} (h0 : p₀ ≠ 0) (h1 : p₁ ≠ 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    p ≠ 0 ∧ ∃ a₀ a₁, Side p p₀ a₀ ∧ Side p p₁ a₁ ∧ (1 - θ) * a₀ + θ * a₁ = 1 := by
  have t0 : p₀⁻¹ ≠ ∞ := by simpa
  have t1 : p₁⁻¹ ≠ ∞ := by simpa
  have p0 : p ≠ 0 := by
    rintro rfl
    rw [ENNReal.inv_zero] at hp
    exact (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top t0,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top t1⟩) hp.symm
  refine ⟨p0, ?_⟩
  rcases eq_or_ne p ∞ with rfl | hpt
  · rw [ENNReal.inv_top, eq_comm, add_eq_zero, mul_eq_zero, mul_eq_zero] at hp
    have e0 : p₀ = ∞ := by
      rcases hp.1 with h | h
      · exact absurd (ENNReal.ofReal_eq_zero.mp h) (by linarith)
      · exact ENNReal.inv_eq_zero.mp h
    have e1 : p₁ = ∞ := by
      rcases hp.2 with h | h
      · exact absurd (ENNReal.ofReal_eq_zero.mp h) (by linarith)
      · exact ENNReal.inv_eq_zero.mp h
    exact ⟨1, 1, .inr ⟨rfl, e0, rfl⟩, .inr ⟨rfl, e1, rfl⟩, by ring⟩
  · refine ⟨_, _, .inl ⟨hpt, rfl⟩, .inl ⟨hpt, rfl⟩, ?_⟩
    have := congrArg ENNReal.toReal hp
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top t0)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top t1), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hθ.le, ENNReal.toReal_inv] at this
    have pp := ENNReal.toReal_pos p0 hpt
    calc _ = p.toReal * ((1 - θ) * p₀⁻¹.toReal + θ * p₁⁻¹.toReal) := by ring
      _ = 1 := by rw [← this, mul_inv_cancel₀ pp.ne']

/-- Step 3: Hölder's inequality on one border. -/
lemma border {T : SimpleFunc α ℂ → β → ℂ} {p q q' : ℝ≥0∞} [ENNReal.HolderConjugate q q'] {M : ℝ}
    (hM : 0 < M) (hq : ∀ f : SimpleFunc α ℂ, f.FinMeasSupp μ → MemLp (T f) q ν)
    (hb : ∀ f : SimpleFunc α ℂ, f.FinMeasSupp μ → eLpNorm (T f) q ν ≤ .ofReal M * eLpNorm f p μ)
    {f : SimpleFunc α ℂ} (hf : f.FinMeasSupp μ) (hf1 : eLpNorm f p μ ≤ 1)
    {h : SimpleFunc β ℂ} (hh1 : eLpNorm h q' ν ≤ 1) :
    ‖∫ x, T f x * h x ∂ν‖ ≤ M := by
  rw [← ENNReal.ofReal_le_ofReal_iff hM.le, ofReal_norm]
  calc _ ≤ ∫⁻ x, ‖(T f • (h : β → ℂ)) x‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ ≤ eLpNorm (T f • (h : β → ℂ)) 1 ν := lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm (T f) q ν * eLpNorm h q' ν :=
      eLpNorm_smul_le_mul_eLpNorm (hq f hf).aestronglyMeasurable h.aestronglyMeasurable
    _ ≤ (.ofReal M * 1) * 1 := mul_le_mul' ((hb f hf).trans (mul_le_mul' le_rfl hf1)) hh1
    _ = _ := by simp

/-! ### Step 4: the conclusion -/

/-- ana.sobolev.riesz-thorin.proof. The theorem of Riesz and Thorin, for all exponents from
`1` to `∞`. -/
theorem riesz_thorin [SigmaFinite ν] {T : SimpleFunc α ℂ → β → ℂ} (hT : IsLinear μ ν T)
    (hm : ∀ f : SimpleFunc α ℂ, f.FinMeasSupp μ → AEStronglyMeasurable (T f) ν)
    {p₀ p₁ q₀ q₁ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ f : SimpleFunc α ℂ, f.FinMeasSupp μ → eLpNorm (T f) q₀ ν ≤ .ofReal M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : SimpleFunc α ℂ, f.FinMeasSupp μ → eLpNorm (T f) q₁ ν ≤ .ofReal M₁ * eLpNorm f p₁ μ)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) {p q : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (f : SimpleFunc α ℂ) (hf : f.FinMeasSupp μ) :
    eLpNorm (T f) q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  -- the conjugate exponents
  let q₀' := ENNReal.conjExponent q₀
  let q₁' := ENNReal.conjExponent q₁
  have c0 : ENNReal.HolderConjugate q₀ q₀' := .conjExponent hq₀
  have c1 : ENNReal.HolderConjugate q₁ q₁' := .conjExponent hq₁
  let q' := (ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹)⁻¹
  have hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹ := inv_inv _
  have cq : ENNReal.HolderConjugate q q' := by
    rw [ENNReal.holderConjugate_iff, hq, hq']
    calc _ = ENNReal.ofReal (1 - θ) * (q₀⁻¹ + q₀'⁻¹) + ENNReal.ofReal θ * (q₁⁻¹ + q₁'⁻¹) := by ring
      _ = _ := by
        rw [ENNReal.HolderConjugate.inv_add_inv_eq_one q₀ q₀', ENNReal.HolderConjugate.inv_add_inv_eq_one q₁ q₁',
          mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) hθ.le]; simp
  have ne {x : ℝ≥0∞} (h : 1 ≤ x) : x ≠ 0 := (zero_lt_one.trans_le h).ne'
  have ne0 : q₀' ≠ 0 := ENNReal.HolderConjugate.ne_zero q₀' q₀
  have ne1 : q₁' ≠ 0 := ENNReal.HolderConjugate.ne_zero q₁' q₁
  obtain ⟨p0, a₀, a₁, s0, s1, hs⟩ := exponents (ne hp₀) (ne hp₁) hθ hθ' hp
  obtain ⟨q0, b₀, b₁, t0, t1, ht⟩ := exponents ne0 ne1 hθ hθ' hq'
  have m0 (f : SimpleFunc α ℂ) (hf : f.FinMeasSupp μ) : MemLp (T f) q₀ ν :=
    (memLp_iff_eLpNorm_of_ne_zero (ne hq₀)).mpr ((h₀ f hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fin_memLp hf p₀).eLpNorm_lt_top))
  have m1 (f : SimpleFunc α ℂ) (hf : f.FinMeasSupp μ) : MemLp (T f) q₁ ν :=
    (memLp_iff_eLpNorm_of_ne_zero (ne hq₁)).mpr ((h₁ f hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fin_memLp hf p₁).eLpNorm_lt_top))
  have K0 : 0 ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by positivity
  -- the bound for functions of norm at most one
  have unit (f : SimpleFunc α ℂ) (hf : f.FinMeasSupp μ) (hf1 : eLpNorm f p μ ≤ 1) :
      eLpNorm (T f) q ν ≤ ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) := by
    refine test_image (q' := q') (hm f hf) K0 (fun E _ hE => ?_) fun h hh hh1 => ?_
    · have : IsFiniteMeasure (ν.restrict E) := ⟨by simpa using hE⟩
      exact ((m0 f hf).restrict E).integrable hq₀
    have mid : ∫ x, T f x * h x ∂ν = onStrip T ν a₀ a₁ b₀ b₁ f h θ := by
      rw [onStrip_eq (q := q₀) (q' := q₀') hT m0 a₀ a₁ b₀ b₁ hf hh]
      rw [map_same f (pw_mid hs), map_same h (pw_mid ht)]
    obtain ⟨B, hB⟩ := onStrip_bounded (ν := ν) T a₀ a₁ b₀ b₁ f h
    have d := onStrip_differentiable (ν := ν) T a₀ a₁ b₀ b₁ f h
    have := Conformal.ThreeLines.threeLines hB d.continuous.continuousOn d.differentiableOn hM₀ hM₁
      (fun z hz => by
        rw [onStrip_eq (q := q₀) (q' := q₀') hT m0 a₀ a₁ b₀ b₁ hf hh]
        refine border (p := p₀) (q := q₀) (q' := q₀') hM₀ m0 h₀ (hf.map (by simp [pw]))
          (side_norm (f := f) (p := p) p0 (ne hp₀) s0 (fun x => ?_) hf1)
          (side_norm (f := h) (p := q') q0 ne0 t0 (fun x => ?_) hh1)
        all_goals rw [SimpleFunc.map_apply, pw_norm, hz]; simp)
      (fun z hz => by
        rw [onStrip_eq (q := q₀) (q' := q₀') hT m0 a₀ a₁ b₀ b₁ hf hh]
        refine border (p := p₁) (q := q₁) (q' := q₁') hM₁ m1 h₁ (hf.map (by simp [pw]))
          (side_norm (f := f) (p := p) p0 (ne hp₁) s1 (fun x => ?_) hf1)
          (side_norm (f := h) (p := q') q0 ne1 t1 (fun x => ?_) hh1)
        all_goals rw [SimpleFunc.map_apply, pw_norm, hz]; simp)
      (θ : ℂ) ⟨by simpa using hθ.le, by simpa using hθ'.le⟩
    rw [mid]
    simpa using this
  -- multiply by a constant
  have fp := (fin_memLp hf p).eLpNorm_lt_top.ne
  rcases eq_or_ne (eLpNorm f p μ) 0 with h | h
  · have z : (f : α → ℂ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff p0).mp h
    have : eLpNorm (T f) q₀ ν = 0 := by
      have := h₀ f hf
      rw [eLpNorm_congr_ae z, eLpNorm_zero, mul_zero] at this
      exact le_antisymm this zero_le
    rw [eLpNorm_congr_ae ((eLpNorm_eq_zero_iff (ne hq₀)).mp this), eLpNorm_zero]
    exact zero_le
  · set N := (eLpNorm f p μ).toReal
    have N0 : 0 < N := ENNReal.toReal_pos h fp
    have eN : eLpNorm f p μ = ENNReal.ofReal N := (ENNReal.ofReal_toReal fp).symm
    have u := unit (((N⁻¹ : ℝ) : ℂ) • f) (smul_fin hf _) (by
      rw [FunLike.coe_smul, eLpNorm_const_smul, eN, ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ N0.ne', ENNReal.ofReal_one])
    rw [eLpNorm_congr_ae (hT.smul _ f hf), eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos N0] at u
    rw [eN, mul_comm]
    exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr N0).ne' ENNReal.ofReal_ne_top).mp u

end Arche.Lessons.SobolevSpaces.RieszThorin

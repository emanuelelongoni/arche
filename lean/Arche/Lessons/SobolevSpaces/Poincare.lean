import Arche.Lessons.SobolevSpaces.Shared
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
Poincaré's inequalities: functions with zero boundary values in a strip, and functions with mean
zero on a cube.
-/

namespace Arche.Lessons.SobolevSpaces.Poincare
open MeasureTheory Filter Topology Set
open Arche.Lessons.SobolevSpaces.Basic Arche.Lessons.SobolevSpaces.Shared
open scoped ENNReal ContDiff Gradient

variable {m n : ℕ} {p : ℝ≥0∞}

/-- The power of an integral is bounded by the integral of the power. -/
lemma power {β : Type*} [MeasurableSpace β] {ν : Measure β} {F : β → ℝ≥0∞} (hF : AEMeasurable F ν)
    {q : ℝ} (hq : 1 ≤ q) : (∫⁻ y, F y ∂ν) ^ q ≤ ν univ ^ (q - 1) * ∫⁻ y, F y ^ q ∂ν := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  have c := Real.HolderConjugate.conjExponent hq
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν c hF (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h
  calc _ ≤ ((∫⁻ y, F y ^ q ∂ν) ^ (1 / q) * ν univ ^ (1 / q.conjExponent)) ^ q :=
        ENNReal.rpow_le_rpow h (by linarith)
    _ = _ := by
        have q1 : q - 1 ≠ 0 := by linarith
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel (by linarith), ENNReal.rpow_one, mul_comm]
        congr 2
        rw [Real.conjExponent]; field_simp

/-- Step 1 for test functions. -/
lemma strip_test {U : Set (E (m + 1))} {a d : ℝ}
    (hs : ∀ x ∈ U, a < x 0 ∧ x 0 < a + d) (hp : 1 ≤ p) (hp' : p ≠ ⊤) {f : E (m + 1) → ℝ}
    (hf : IsTest U f) :
    eLpNorm f p volume ≤ ENNReal.ofReal d * eLpNorm (partial' 0 f) p volume := by
  have p0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have q1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have q0 : 0 < p.toReal := by linarith
  have hf1 : ContDiff ℝ 1 f := hf.smooth.of_le (by simp)
  have cf := hf1.continuous
  have cd := continuous_partial hf1 0
  let I := Ioc a (a + d)
  have vI : volume I = ENNReal.ofReal d := by simp [I]
  -- outside of the strip the function and its derivative are zero
  have out {u : E (m + 1) → ℝ} (hu : tsupport u ⊆ U) (y : Fin m → ℝ) (t : ℝ) (ht : t ∉ I) :
      u (place 0 y t) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun k => ht ?_
    have := hs _ (hu k)
    rw [place_same] at this
    exact ⟨this.1, this.2.le⟩
  have key : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ≤
      ENNReal.ofReal d ^ p.toReal * ∫⁻ x, ‖partial' 0 f x‖ₑ ^ p.toReal := by
    rw [lintegral_place 0 (cf.measurable.eNorm.pow_const _).aemeasurable,
      lintegral_place 0 (cd.measurable.eNorm.pow_const _).aemeasurable,
      ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono fun y => ?_
    have cl : Continuous fun t => partial' 0 f (place 0 y t) :=
      cd.comp ((continuous_place 0).comp (by fun_prop : Continuous fun t : ℝ => (y, t)))
    have point (t : ℝ) : ‖f (place 0 y t)‖ₑ ≤ ∫⁻ s in I, ‖partial' 0 f (place 0 y s)‖ₑ := by
      have h := (line_compact 0 hf.compact y).integral_Iic_deriv_eq (line_smooth 0 hf1 y) t
      rw [← h]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans ?_)
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun s => ?_
      rw [(line_hasDerivAt 0 hf1 y s).deriv]
      by_cases k : s ∈ I
      · rw [indicator_of_mem k]
      · simp [out (hf.pderiv 0).supp y s k]
    let J := ∫⁻ s in I, ‖partial' 0 f (place 0 y s)‖ₑ ^ p.toReal
    calc _ = ∫⁻ t in I, ‖f (place 0 y t)‖ₑ ^ p.toReal := by
          rw [← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun t => ?_
          by_cases k : t ∈ I
          · rw [indicator_of_mem k]
          · rw [indicator_of_notMem k, out hf.supp y t k]; simp [q0]
      _ ≤ ∫⁻ _ in I, ENNReal.ofReal d ^ (p.toReal - 1) * J := by
          refine lintegral_mono fun t => (ENNReal.rpow_le_rpow (point t) q0.le).trans ?_
          have := power (ν := volume.restrict I) cl.measurable.eNorm.aemeasurable q1
          rwa [Measure.restrict_apply_univ, vI] at this
      _ = ENNReal.ofReal d ^ p.toReal * J := by
          rw [lintegral_const, Measure.restrict_apply_univ, vI, mul_right_comm]
          congr 1
          nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal d)]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
      _ ≤ _ := by gcongr; exact setLIntegral_le_lintegral _ _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 hp' cf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal p0 hp' cd.aestronglyMeasurable]
  calc _ ≤ _ := ENNReal.rpow_le_rpow key (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel q0.ne', ENNReal.rpow_one]

/-- Step 1, part (a). The inequality passes to limits in `W^{1,p}`. -/
theorem strip {U : Set (E (m + 1))} {a d : ℝ} (hs : ∀ x ∈ U, a < x 0 ∧ x 0 < a + d) (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {f : E (m + 1) → ℝ} {g : E (m + 1) → E (m + 1)} (h : HasGrad0 U p f g) :
    eLpNorm f p (volume.restrict U) ≤
      ENNReal.ofReal d * eLpNorm (fun x => g x 0) p (volume.restrict U) := by
  rcases U.eq_empty_or_nonempty with rfl | -
  · simp
  obtain ⟨φ, tφ, l⟩ := h.limit
  have res {u : E (m + 1) → ℝ} (hu : IsTest U u) :
      eLpNorm u p (volume.restrict U) = eLpNorm u p volume :=
    eLpNorm_restrict_eq_of_support_subset hu.smooth.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans hu.supp)
  have c (j) : eLpNorm ((fun x => ∇ (φ j) x 0) - fun x => g x 0) p (volume.restrict U) ≤
      eLpNorm (∇ (φ j) - g) p (volume.restrict U) :=
    eLpNorm_apply_le (((tφ j).grad_memLp _).sub h.grad_mem).aestronglyMeasurable 0
  have lim : Tendsto (fun j => eLpNorm (φ j - f) p (volume.restrict U) + ENNReal.ofReal d *
      (eLpNorm (∇ (φ j) - g) p (volume.restrict U) +
        eLpNorm (fun x => g x 0) p (volume.restrict U))) atTop
      (𝓝 (0 + ENNReal.ofReal d * (0 + eLpNorm (fun x => g x 0) p (volume.restrict U)))) :=
    l.fst.add (ENNReal.Tendsto.const_mul (l.snd.add tendsto_const_nhds) (.inr (by simp)))
  simp only [zero_add] at lim
  refine ge_of_tendsto' lim fun j => ?_
  calc _ = eLpNorm ((f - φ j) + φ j) p (volume.restrict U) := by rw [sub_add_cancel]
    _ ≤ _ := eLpNorm_add_le hp
    _ ≤ _ := by
        rw [eLpNorm_sub_comm f, res (tφ j)]
        gcongr
        refine (strip_test hs hp hp' (tφ j)).trans ?_
        gcongr
        rw [← res ((tφ j).pderiv 0)]
        have e : partial' 0 (φ j) = ((fun x => ∇ (φ j) x 0) - fun x => g x 0) + fun x => g x 0 := by
          ext x; simp [grad_apply]
        rw [e]
        exact (eLpNorm_add_le hp).trans (by gcongr; exact c j)

/-! ### Part (b) -/

/-- The first `k` coordinates of `x` and the others of `y`. -/
def mix (k : ℕ) (x y : Fin n → ℝ) (j : Fin n) : ℝ := if (j : ℕ) < k then x j else y j

lemma mix_zero (x y : Fin n → ℝ) : mix 0 x y = y := by ext; simp [mix]
lemma mix_all (x y : Fin n → ℝ) : mix n x y = x := by ext; simp [mix]

lemma update_mix (i : Fin n) (x y : Fin n → ℝ) : Function.update (mix i x y) i (y i) = mix i x y := by
  rw [show y i = mix i x y i by simp [mix], Function.update_eq_self]

lemma update_mix_succ (i : Fin n) (x y : Fin n → ℝ) :
    Function.update (mix i x y) i (x i) = mix (i + 1) x y := by
  ext j
  by_cases h : j = i
  · subst h; simp [mix]
  · have : (j : ℕ) ≠ i := fun k => h (Fin.ext k)
    rw [Function.update_of_ne h]
    simp only [mix]
    congr 1
    simp only [eq_iff_iff]; omega

lemma measurable_mix (k : ℕ) : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => mix k z.1 z.2 := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : (j : ℕ) < k <;> simp only [mix, h, ite_true, ite_false] <;> fun_prop

/-- In the `i`-th term the integrand does not depend on `n` of the `2n` variables `x`, `y`. -/
lemma integral_mix (ν : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] (k : ℕ)
    {Φ : (Fin n → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, ∫⁻ y, Φ (mix k x y) ∂Measure.pi ν ∂Measure.pi ν =
      Measure.pi ν univ * ∫⁻ w, Φ w ∂Measure.pi ν := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have he : MeasurePreserving e _ _ := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) ν ν
  let s (j : Fin n) (z : ℝ × ℝ) : ℝ × ℝ := if (j : ℕ) < k then z else z.swap
  have hs (j) : MeasurePreserving (s j) ((ν j).prod (ν j)) ((ν j).prod (ν j)) := by
    by_cases h : (j : ℕ) < k
    · simpa only [s, h, ite_true] using! MeasurePreserving.id _
    · simpa only [s, h, ite_false] using Measure.measurePreserving_swap
  have hT := he.comp ((measurePreserving_pi _ _ hs).comp he.symm)
  have fst (z : (Fin n → ℝ) × (Fin n → ℝ)) :
      ((e ∘ (fun a j => s j (a j)) ∘ e.symm) z).1 = mix k z.1 z.2 := by
    ext j
    change (s j (z.1 j, z.2 j)).1 = _
    by_cases h : (j : ℕ) < k <;> simp [s, mix, h]
  calc _ = ∫⁻ z, Φ (mix k z.1 z.2) ∂(Measure.pi ν).prod (Measure.pi ν) :=
        (lintegral_prod _ (hΦ.comp (measurable_mix k)).aemeasurable).symm
    _ = ∫⁻ z, Φ z.1 ∂(Measure.pi ν).prod (Measure.pi ν) := by
        have := hT.lintegral_comp (hΦ.comp measurable_fst)
        simp only [Function.comp_apply (f := Φ), fst] at this
        exact this
    _ = _ := by
        rw [lintegral_prod (fun z => Φ z.1) (hΦ.comp measurable_fst).aemeasurable]
        simp only [lintegral_const]
        rw [lintegral_mul_const _ hΦ, mul_comm]

lemma sum_mix (ν : Measure (Fin n → ℝ)) [SFinite ν] {Φ : Fin n → (Fin n → ℝ) → ℝ≥0∞}
    (hΦ : ∀ i, Measurable (Φ i)) :
    ∫⁻ x, ∫⁻ y, ∑ i : Fin n, Φ i (mix i x y) ∂ν ∂ν =
      ∑ i : Fin n, ∫⁻ x, ∫⁻ y, Φ i (mix i x y) ∂ν ∂ν := by
  have m (i : Fin n) : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => Φ i (mix i z.1 z.2) :=
    (hΦ i).comp (measurable_mix i)
  rw [← lintegral_finsetSum _ fun i _ => (m i).lintegral_prod_right']
  exact lintegral_congr fun x => lintegral_finsetSum _ fun i _ => (m i).comp measurable_prodMk_left

/-- Integrating a function of `w` over the `i`-th coordinate and then over all coordinates. -/
lemma integral_update (ν : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] (i : Fin n)
    {H : (Fin n → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w, ∫⁻ t, H (Function.update w i t) ∂ν i ∂Measure.pi ν =
      ν i univ * ∫⁻ w, H w ∂Measure.pi ν := by
  let Φ : (Fin n → ℝ) → ℝ≥0∞ := fun w => ∫⁻ t, H (Function.update w i t) ∂ν i
  have hΦ : Measurable Φ := by
    have := hH.lmarginal ν (s := {i})
    rwa [lmarginal_singleton] at this
  have u : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) := by simp
  have ni : i ∉ Finset.univ.erase i := by simp
  have a := lmarginal_insert' (μ := ν) H hH ni
  have b := lmarginal_insert' (μ := ν) Φ hΦ ni
  have c : (fun w => ∫⁻ t, Φ (Function.update w i t) ∂ν i) = fun w => ν i univ * Φ w := by
    ext w; simp [Φ, mul_comm]
  rw [← u] at a b
  have z : Fin n → ℝ := 0
  rw [lintegral_eq_lmarginal_univ z, lintegral_eq_lmarginal_univ z, a]
  change (∫⋯∫⁻_Finset.univ, Φ ∂ν) z = _
  rw [b, c]
  exact lintegral_const_mul _ (hΦ.comp measurable_updateFinset)

/-- The core of step 2, for the closed cube with the corner `c` and the side `d`. -/
lemma cube_core {c : Fin n → ℝ} {d : ℝ} {F : (Fin n → ℝ) → ℝ} {D : Fin n → (Fin n → ℝ) → ℝ}
    (mD : ∀ i, Measurable (D i))
    (cD : ∀ i, ContinuousOn (D i) (univ.pi fun i => Icc (c i) (c i + d)))
    (der : ∀ i, ∀ w ∈ univ.pi fun i => Icc (c i) (c i + d),
      HasDerivAt (fun t => F (Function.update w i t)) (D i w) (w i)) {q : ℝ} (hq : 1 ≤ q) :
    let ν := Measure.pi fun i => volume.restrict (Icc (c i) (c i + d))
    ∫⁻ x, ∫⁻ y, ‖F x - F y‖ₑ ^ q ∂ν ∂ν ≤ (n : ℝ≥0∞) ^ (q - 1) * ENNReal.ofReal d ^ (q - 1) *
      (ν univ * ENNReal.ofReal d) * ∑ i, ∫⁻ w, ‖D i w‖ₑ ^ q ∂ν := by
  intro ν
  let I (i : Fin n) := Icc (c i) (c i + d)
  let Q := univ.pi I
  have q0 : 0 ≤ q := by linarith
  have aeQ : ∀ᵐ x ∂ν, x ∈ Q := by
    have : ν = volume.restrict Q := (Measure.restrict_pi_pi (fun _ => volume) I).symm
    rw [this]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  have mixQ (k : ℕ) {x y} (hx : x ∈ Q) (hy : y ∈ Q) : mix k x y ∈ Q := by
    intro j _
    by_cases h : (j : ℕ) < k
    · simpa [mix, h] using hx j (mem_univ _)
    · simpa [mix, h] using hy j (mem_univ _)
  have upQ {w} (hw : w ∈ Q) (i) {t} (ht : t ∈ I i) : Function.update w i t ∈ Q := by
    intro j _
    by_cases h : j = i
    · subst h; simpa using ht
    · simpa [h] using hw j (mem_univ _)
  -- one coordinate is changed
  have seg {w} (hw : w ∈ Q) (i) {s t} (hs : s ∈ I i) (ht : t ∈ I i) :
      ‖F (Function.update w i s) - F (Function.update w i t)‖ₑ ≤
        ∫⁻ τ in I i, ‖D i (Function.update w i τ)‖ₑ := by
    have sub : uIcc t s ⊆ I i := uIcc_subset_Icc ht hs
    have cu : Continuous fun τ => Function.update w i τ := continuous_const.update i continuous_id
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := s)
      (f := fun τ => F (Function.update w i τ)) (f' := fun τ => D i (Function.update w i τ))
      (fun τ hτ => by simpa using der i _ (upQ hw i (sub hτ)))
      (((cD i).comp cu.continuousOn fun τ hτ => upQ hw i (sub hτ)).intervalIntegrable)
    rw [← h, intervalIntegral.intervalIntegral_eq_integral_uIoc, eNorm_smul]
    have one : ‖(if t ≤ s then 1 else -1 : ℝ)‖ₑ = 1 := by split_ifs <;> simp
    rw [one, one_mul]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono_set (uIoc_subset_uIcc.trans sub))
  let Φ (i : Fin n) (w : Fin n → ℝ) : ℝ≥0∞ :=
    ∫⁻ t in I i, ‖D i (Function.update w i t)‖ₑ ^ q
  have mH (i) : Measurable fun w => ‖D i w‖ₑ ^ q := (mD i).eNorm.pow_const q
  have mΦ (i) : Measurable (Φ i) := by
    have := (mH i).lmarginal (fun i => volume.restrict (I i)) (s := {i})
    rwa [lmarginal_singleton] at this
  -- from `y` to `x` by changing one coordinate after the other
  have path {x y} (hx : x ∈ Q) (hy : y ∈ Q) : ‖F x - F y‖ₑ ^ q ≤
      (n : ℝ≥0∞) ^ (q - 1) * ENNReal.ofReal d ^ (q - 1) * ∑ i : Fin n, Φ i (mix i x y) := by
    let S (i : Fin n) : ℝ≥0∞ := ∫⁻ τ in I i, ‖D i (Function.update (mix i x y) i τ)‖ₑ
    have t : ‖F x - F y‖ₑ ≤ ∑ i, S i := by
      have e : F x - F y = ∑ i : Fin n, (F (mix (i + 1) x y) - F (mix i x y)) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => F (mix (k + 1) x y) - F (mix k x y)),
          Finset.sum_range_sub (fun k => F (mix k x y)), mix_all, mix_zero]
      rw [e]
      refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have := seg (mixQ i hx hy) i (hx i (mem_univ _)) (hy i (mem_univ _))
      rwa [update_mix, update_mix_succ] at this
    have mS (i) : S i ^ q ≤ ENNReal.ofReal d ^ (q - 1) * Φ i (mix i x y) := by
      have := power (ν := volume.restrict (I i)) (F := fun τ => ‖D i (Function.update (mix i x y) i τ)‖ₑ)
        ((mD i).comp (measurable_update _)).eNorm.aemeasurable hq
      simpa [I] using this
    calc _ ≤ (∑ i, S i) ^ q := ENNReal.rpow_le_rpow t q0
      _ ≤ (n : ℝ≥0∞) ^ (q - 1) * ∑ i, S i ^ q := by
          have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ) S hq
          simpa using this
      _ ≤ (n : ℝ≥0∞) ^ (q - 1) * ∑ i, ENNReal.ofReal d ^ (q - 1) * Φ i (mix i x y) := by
          gcongr with i; exact mS i
      _ = _ := by rw [← Finset.mul_sum, mul_assoc]
  have ct : (n : ℝ≥0∞) ^ (q - 1) * ENNReal.ofReal d ^ (q - 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
  calc _ ≤ ∫⁻ x, ∫⁻ y, (n : ℝ≥0∞) ^ (q - 1) * ENNReal.ofReal d ^ (q - 1) *
          ∑ i : Fin n, Φ i (mix i x y) ∂ν ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [aeQ] with x hx
        refine lintegral_mono_ae ?_
        filter_upwards [aeQ] with y hy
        exact path hx hy
    _ = (n : ℝ≥0∞) ^ (q - 1) * ENNReal.ofReal d ^ (q - 1) *
          ∑ i : Fin n, ∫⁻ x, ∫⁻ y, Φ i (mix i x y) ∂ν ∂ν := by
        simp only [lintegral_const_mul' _ _ ct]
        congr 1
        exact sum_mix ν mΦ
    _ = _ := by
        have a (i : Fin n) : ∫⁻ x, ∫⁻ y, Φ i (mix i x y) ∂ν ∂ν =
            ν univ * ENNReal.ofReal d * ∫⁻ w, ‖D i w‖ₑ ^ q ∂ν := by
          have b := integral_update (fun i => volume.restrict (I i)) i (mH i)
          have c : volume.restrict (I i) univ = ENNReal.ofReal d := by simp [I]
          rw [c] at b
          rw [integral_mix _ _ (mΦ i), mul_assoc]
          exact congrArg _ b
        simp only [a]
        rw [← Finset.mul_sum, mul_assoc _ (ν univ * _)]

/-- Step 2, part (b), for the closed cube `Q` with the corner `c` and the side `d > 0`. -/
theorem cube {c : E n} {d : ℝ} (hd : 0 < d) {V : Set (E n)} (hV : IsOpen V)
    (hQ : {x : E n | ∀ i, x i ∈ Icc (c i) (c i + d)} ⊆ V) {f : E n → ℝ} (hf : ContDiffOn ℝ 1 f V)
    {q : ℝ} (hq : 1 ≤ q) :
    let Q := {x : E n | ∀ i, x i ∈ Icc (c i) (c i + d)}
    let mean := (∫ x in Q, f x) / volume.real Q
    ∫ x in Q, |f x - mean| ^ q ≤ (n : ℝ) ^ (q - 1) * d ^ q * ∑ i, ∫ x in Q, |partial' i f x| ^ q := by
  intro Q mean
  have q0 : 0 < q := by linarith
  let R : Set (Fin n → ℝ) := univ.pi fun i => Icc (c i) (c i + d)
  let ν := Measure.pi fun i => volume.restrict (Icc (c i) (c i + d))
  have hν : ν = volume.restrict R := (Measure.restrict_pi_pi (fun _ => volume) _).symm
  let T : (Fin n → ℝ) → E n := WithLp.toLp 2
  have cT : Continuous T := PiLp.continuous_toLp 2 _
  have pre : T ⁻¹' Q = R := by ext x; simp only [Q, R, T, mem_univ_pi]; rfl
  have maps {x} (hx : x ∈ R) : T x ∈ Q := by rw [← pre] at hx; exact hx
  have hT : MeasurePreserving T ν (volume.restrict Q) := by
    have clQ : IsClosed Q := by
      simp only [Q, ofPred_forall]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop : Continuous fun x : E n => x i)
    have := (PiLp.volume_preserving_toLp (Fin n)).restrict_preimage clQ.measurableSet
    change MeasurePreserving T (volume.restrict (T ⁻¹' Q)) _ at this
    rwa [pre, ← hν] at this
  have emb : MeasurableEmbedding T := (MeasurableEquiv.toLp 2 _).measurableEmbedding
  have cR : IsCompact R := isCompact_univ_pi fun _ => isCompact_Icc
  have vR : ν univ = ENNReal.ofReal d ^ n := by simp [ν, Measure.pi_univ]
  let F := f ∘ T
  let D (i : Fin n) := partial' i f ∘ T
  have diff {x} (hx : x ∈ Q) : DifferentiableAt ℝ f x :=
    (hf.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hQ hx))
  have cF : ContinuousOn F R := hf.continuousOn.comp cT.continuousOn fun x hx => hQ (maps hx)
  have mD (i) : Measurable (D i) := (measurable_fderiv_apply_const ℝ f (unit i)).comp cT.measurable
  have cD (i) : ContinuousOn (D i) R :=
    ((hf.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const).comp
      cT.continuousOn fun x hx => hQ (maps hx)
  have der (i) (w) (hw : w ∈ R) : HasDerivAt (fun t => F (Function.update w i t)) (D i w) (w i) := by
    have a : HasDerivAt (fun t => T (Function.update w i t)) (unit i) (w i) := by
      have e : (fun t => T (Function.update w i t)) = fun t => T w + (t - w i) • unit i := by
        ext t j
        by_cases h : j = i
        · subst h; simp [T]
        · simp [T, h]
      rw [e]
      simpa using (((hasDerivAt_id (w i)).sub_const (w i)).smul_const (unit i)).const_add (T w)
    have b : HasFDerivAt f (fderiv ℝ f (T w)) (T (Function.update w i (w i))) := by
      rw [Function.update_eq_self]; exact (diff (maps hw)).hasFDerivAt
    exact b.comp_hasDerivAt _ a
  have core := cube_core mD cD der hq
  change ∫⁻ x, ∫⁻ y, ‖F x - F y‖ₑ ^ q ∂ν ∂ν ≤ _ * (ν univ * _) * ∑ i, ∫⁻ w, ‖D i w‖ₑ ^ q ∂ν at core
  have fin : IsFiniteMeasure ν := by infer_instance
  have v0 : ν univ ≠ 0 := by rw [vR]; simp [hd]
  have vt : ν univ ≠ ⊤ := measure_ne_top _ _
  have aeR : ∀ᵐ x ∂ν, x ∈ R := by rw [hν]; exact ae_restrict_mem cR.measurableSet
  have iF : Integrable F ν := by rw [hν]; exact cF.integrableOn_compact cR
  have mean_eq : mean = (∫ y, F y ∂ν) / ν.real univ := by
    have a : ∫ x in Q, f x = ∫ y, F y ∂ν := (hT.integral_comp emb f).symm
    have b : volume.real Q = ν.real univ := by
      have := hT.measure_preimage_emb emb univ
      rw [preimage_univ, Measure.restrict_apply_univ] at this
      simp [Measure.real, this]
    rw [← b, ← a]
  have r0 : ν.real univ ≠ 0 := by simp [Measure.real, ENNReal.toReal_eq_zero_iff, v0, vt]
  -- the difference from the mean is a mean of differences
  have jen (x) : ‖F x - mean‖ₑ ^ q ≤ (ν univ)⁻¹ * ∫⁻ y, ‖F x - F y‖ₑ ^ q ∂ν := by
    have e : ν.real univ * (F x - mean) = ∫ y, (F x - F y) ∂ν := by
      rw [integral_sub (integrable_const _) iF, integral_const, mean_eq, smul_eq_mul]
      field_simp
    have a : ν univ * ‖F x - mean‖ₑ ≤ ∫⁻ y, ‖F x - F y‖ₑ ∂ν := by
      have := eNorm_integral_le_lintegral_eNorm (μ := ν) fun y => F x - F y
      rwa [← e, eNorm_mul, Real.eNorm_of_nonneg measureReal_nonneg, Measure.real,
        ENNReal.ofReal_toReal vt] at this
    have pw : (∫⁻ y, ‖F x - F y‖ₑ ∂ν) ^ q ≤ ν univ ^ (q - 1) * ∫⁻ y, ‖F x - F y‖ₑ ^ q ∂ν :=
      power (F := fun y => ‖F x - F y‖ₑ)
        (aestronglyMeasurable_const.sub iF.aestronglyMeasurable).eNorm hq
    have b := (ENNReal.rpow_le_rpow a q0.le).trans pw
    rw [ENNReal.mul_rpow_of_nonneg _ _ q0.le] at b
    have s : ν univ ^ q = ν univ ^ (q - 1) * ν univ := by
      nth_rw 3 [← ENNReal.rpow_one (ν univ)]
      rw [← ENNReal.rpow_add _ _ v0 vt, sub_add_cancel]
    rw [s, mul_assoc] at b
    have b' := (ENNReal.mul_le_mul_iff_right (by simp [ENNReal.rpow_eq_zero_iff, v0, vt])
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) vt)).mp b
    calc _ = (ν univ)⁻¹ * (ν univ * ‖F x - mean‖ₑ ^ q) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel v0 vt, one_mul]
      _ ≤ _ := by gcongr
  have fine : ∫⁻ x, ‖F x - mean‖ₑ ^ q ∂ν ≤
      ENNReal.ofReal ((n : ℝ) ^ (q - 1) * d ^ q) * ∑ i, ∫⁻ w, ‖D i w‖ₑ ^ q ∂ν := by
    calc _ ≤ ∫⁻ x, (ν univ)⁻¹ * ∫⁻ y, ‖F x - F y‖ₑ ^ q ∂ν ∂ν := lintegral_mono jen
      _ = (ν univ)⁻¹ * ∫⁻ x, ∫⁻ y, ‖F x - F y‖ₑ ^ q ∂ν ∂ν :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr v0)
      _ ≤ (ν univ)⁻¹ * ((n : ℝ≥0∞) ^ (q - 1) * ENNReal.ofReal d ^ (q - 1) *
            (ν univ * ENNReal.ofReal d) * ∑ i, ∫⁻ w, ‖D i w‖ₑ ^ q ∂ν) := by gcongr
      _ = _ := by
          have a : ENNReal.ofReal d ^ (q - 1) * ENNReal.ofReal d = ENNReal.ofReal (d ^ q) := by
            nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal d)]
            rw [← ENNReal.rpow_add _ _ (by simpa using hd) (by simp), sub_add_cancel,
              ENNReal.ofReal_rpow_of_pos hd]
          rw [ENNReal.ofReal_mul (by positivity), ← a,
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), ENNReal.ofReal_natCast]
          calc _ = ((ν univ)⁻¹ * ν univ) * ((n : ℝ≥0∞) ^ (q - 1) * (ENNReal.ofReal d ^ (q - 1) *
                ENNReal.ofReal d) * ∑ i, ∫⁻ w, ‖D i w‖ₑ ^ q ∂ν) := by ring
            _ = _ := by rw [ENNReal.inv_mul_cancel v0 vt, one_mul]
  -- back to integrals of real functions
  have conv {u : (Fin n → ℝ) → ℝ} (hu : ContinuousOn u R) :
      ENNReal.ofReal (∫ x, |u x| ^ q ∂ν) = ∫⁻ x, ‖u x‖ₑ ^ q ∂ν := by
    have i : Integrable (fun x => |u x| ^ q) ν := by
      rw [hν]
      exact (hu.abs.rpow_const fun _ _ => .inr q0.le).integrableOn_compact cR
    rw [ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) q0.le, ← Real.norm_eq_abs, ofReal_norm]
  have l : ∫ x in Q, |f x - mean| ^ q = ∫ x, |F x - mean| ^ q ∂ν :=
    (hT.integral_comp emb fun x => |f x - mean| ^ q).symm
  have r (i) : ∫ x in Q, |partial' i f x| ^ q = ∫ x, |D i x| ^ q ∂ν :=
    (hT.integral_comp emb fun x => |partial' i f x| ^ q).symm
  rw [l]
  simp only [r]
  have s0 : 0 ≤ ∑ i, ∫ x, |D i x| ^ q ∂ν :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun x => by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun x => by positivity]
  rw [conv (u := fun x => F x - mean) (cF.sub continuousOn_const)]
  simp only [conv (cD _)]
  exact fine

/-- ana.sobolev.poincare.proof. Both parts, for `1 ≤ p < ∞`. In (a) the dimension is `m + 1`,
and the first coordinate has the number `0`. -/
theorem poincare {q : ℝ} (hq : 1 ≤ q) :
    (∀ (m : ℕ) (U : Set (E (m + 1))) (a d : ℝ), IsOpen U → (∀ x ∈ U, a < x 0 ∧ x 0 < a + d) →
      ∀ f g, HasGrad0 U (ENNReal.ofReal q) f g →
        eLpNorm f (ENNReal.ofReal q) (volume.restrict U) ≤
          ENNReal.ofReal d * eLpNorm (fun x => g x 0) (ENNReal.ofReal q) (volume.restrict U)) ∧
    (∀ (n : ℕ) (c : E n) (d : ℝ), 0 < d → ∀ V : Set (E n), IsOpen V →
      ∀ Q : Set (E n), Q = {x | ∀ i, x i ∈ Icc (c i) (c i + d)} → Q ⊆ V →
      ∀ f, ContDiffOn ℝ 1 f V →
        ∫ x in Q, |f x - (∫ y in Q, f y) / volume.real Q| ^ q ≤
          (n : ℝ) ^ (q - 1) * d ^ q * ∑ i, ∫ x in Q, |partial' i f x| ^ q) := by
  refine ⟨fun m U a d _ hs f g h => strip hs ?_ (by simp) h, ?_⟩
  · simpa using ENNReal.ofReal_le_ofReal hq
  · rintro n c d hd V hV Q rfl hQ f hf
    exact cube hd hV hQ hf hq

end Arche.Lessons.SobolevSpaces.Poincare

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

open MeasureTheory Measure Filter
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.SchurTest

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {K : X × Y → ℝ≥0∞} {u : X → ℝ} {w : Y → ℝ} {p p' : ℝ} {A B : ℝ}

/-- Step 1. The kernel is shared between the weight and the function: Hölder's inequality in the
variable `y`, and then the first condition on the weights. -/
lemma value (hK : Measurable K) (hw : Measurable w) (w0 : ∀ y, 0 < w y) (u0 : ∀ x, 0 < u x)
    (hA : 0 ≤ A) (h : p.HolderConjugate p') {f : Y → ℝ≥0∞} (hf : AEMeasurable f ν) {x : X}
    (hx : ∫⁻ y, K (x, y) * .ofReal (w y ^ p') ∂ν ≤ .ofReal (A * u x ^ p')) :
    (∫⁻ y, K (x, y) * f y ∂ν) ^ p ≤
      .ofReal (A ^ (p / p') * u x ^ p) * ∫⁻ y, K (x, y) * (f y ^ p / .ofReal (w y ^ p)) ∂ν := by
  have p0 := h.pos
  have q0 := h.symm.pos
  let W := fun y => ENNReal.ofReal (w y)
  have W0 (y : Y) : W y ≠ 0 := (ENNReal.ofReal_pos.mpr (w0 y)).ne'
  have mk : Measurable fun y => K (x, y) := hK.comp measurable_prodMk_left
  have mW : Measurable W := hw.ennreal_ofReal
  have split (y : Y) : K (x, y) * f y =
      (K (x, y) ^ (1 / p') * W y) * (K (x, y) ^ (1 / p) * (f y / W y)) := by
    have e : K (x, y) = K (x, y) ^ (1 / p') * K (x, y) ^ (1 / p) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), add_comm,
        one_div, one_div, h.inv_add_inv_eq_one, ENNReal.rpow_one]
    have c : W y * (f y / W y) = f y := ENNReal.mul_div_cancel (W0 y) ENNReal.ofReal_ne_top
    calc K (x, y) * f y = (K (x, y) ^ (1 / p') * K (x, y) ^ (1 / p)) * (W y * (f y / W y)) := by
          rw [← e, c]
      _ = _ := by ring
  have holder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν h.symm
    (f := fun y => K (x, y) ^ (1 / p') * W y) (g := fun y => K (x, y) ^ (1 / p) * (f y / W y))
    ((mk.pow_const _).mul mW).aemeasurable ((mk.pow_const _).aemeasurable.mul (hf.div mW.aemeasurable))
  simp only [Pi.mul_apply, ← split] at holder
  have one (y : Y) : (K (x, y) ^ (1 / p') * W y) ^ p' = K (x, y) * .ofReal (w y ^ p') := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ q0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel q0.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos (w0 y)]
  have two (y : Y) : (K (x, y) ^ (1 / p) * (f y / W y)) ^ p =
      K (x, y) * (f y ^ p / .ofReal (w y ^ p)) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ p0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel p0.ne', ENNReal.rpow_one, ENNReal.div_rpow_of_nonneg _ _ p0.le,
      ENNReal.ofReal_rpow_of_pos (w0 y)]
  simp only [one, two] at holder
  calc _ ≤ ((∫⁻ y, K (x, y) * .ofReal (w y ^ p') ∂ν) ^ (1 / p') *
        (∫⁻ y, K (x, y) * (f y ^ p / .ofReal (w y ^ p)) ∂ν) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow holder p0.le
    _ = (∫⁻ y, K (x, y) * .ofReal (w y ^ p') ∂ν) ^ (p / p') *
        ∫⁻ y, K (x, y) * (f y ^ p / .ofReal (w y ^ p)) ∂ν := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ p0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel p0.ne', ENNReal.rpow_one, one_div_mul_eq_div]
    _ ≤ _ := by
      gcongr
      refine (ENNReal.rpow_le_rpow hx (by positivity)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.rpow_nonneg (u0 x).le _))
        (by positivity), Real.mul_rpow hA (Real.rpow_nonneg (u0 x).le _), ← Real.rpow_mul (u0 x).le,
        mul_div_cancel₀ _ q0.ne']

/-- Step 2 for nonnegative functions. Tonelli's theorem and the second condition. -/
lemma total [SFinite μ] [SFinite ν]
    (hK : Measurable K) (hu : Measurable u) (hw : Measurable w)
    (u0 : ∀ x, 0 < u x) (w0 : ∀ y, 0 < w y) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : p.HolderConjugate p')
    (first : ∀ᵐ x ∂μ, ∫⁻ y, K (x, y) * .ofReal (w y ^ p') ∂ν ≤ .ofReal (A * u x ^ p'))
    (second : ∀ᵐ y ∂ν, ∫⁻ x, K (x, y) * .ofReal (u x ^ p) ∂μ ≤ .ofReal (B * w y ^ p))
    {f : Y → ℝ≥0∞} (hf : AEMeasurable f ν) :
    ∫⁻ x, (∫⁻ y, K (x, y) * f y ∂ν) ^ p ∂μ ≤ .ofReal (A ^ (p / p') * B) * ∫⁻ y, f y ^ p ∂ν := by
  let F := fun y => f y ^ p / ENNReal.ofReal (w y ^ p)
  have mF : AEMeasurable F ν := (hf.pow_const p).div (hw.pow_const p).ennreal_ofReal.aemeasurable
  have mU : Measurable fun x => ENNReal.ofReal (u x ^ p) := (hu.pow_const p).ennreal_ofReal
  have mJ : AEMeasurable (fun z : X × Y => .ofReal (u z.1 ^ p) * (K z * F z.2)) (μ.prod ν) :=
    (mU.comp measurable_fst).aemeasurable.mul (hK.aemeasurable.mul mF.comp_snd)
  have a0 : 0 ≤ A ^ (p / p') := Real.rpow_nonneg hA _
  calc _ ≤ ∫⁻ x, .ofReal (A ^ (p / p')) * ∫⁻ y, .ofReal (u x ^ p) * (K (x, y) * F y) ∂ν ∂μ := by
        refine lintegral_mono_ae (first.mono fun x hx => ?_)
        refine (value hK hw w0 u0 hA h hf hx).trans_eq ?_
        rw [ENNReal.ofReal_mul a0, mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = .ofReal (A ^ (p / p')) * ∫⁻ y, F y * ∫⁻ x, K (x, y) * .ofReal (u x ^ p) ∂μ ∂ν := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap mJ]
      congr 1
      refine lintegral_congr fun y => ?_
      have my : Measurable fun x => K (x, y) * ENNReal.ofReal (u x ^ p) :=
        (hK.comp measurable_prodMk_right).mul mU
      rw [← lintegral_const_mul _ my]
      exact lintegral_congr fun x => by ring
    _ ≤ .ofReal (A ^ (p / p')) * ∫⁻ y, .ofReal B * f y ^ p ∂ν := by
      gcongr 1
      refine lintegral_mono_ae (second.mono fun y hy => ?_)
      refine (mul_le_mul_right hy _).trans_eq ?_
      have c : F y * .ofReal (w y ^ p) = f y ^ p := ENNReal.div_mul_cancel
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (w0 y) p)).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_mul hB, mul_left_comm, c]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul a0, mul_assoc]

/-- ana.interpolation.schur-test.proof. Schur's test: convergence almost everywhere and the bound
of the norm, for complex functions and a kernel with values in `[0,∞]`. -/
theorem certificate [SigmaFinite μ] [SigmaFinite ν]
    (hK : Measurable K) (hu : Measurable u) (hw : Measurable w)
    (u0 : ∀ x, 0 < u x) (w0 : ∀ y, 0 < w y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 1 < p) (h : 1 / p + 1 / p' = 1)
    (first : ∀ᵐ x ∂μ, ∫⁻ y, K (x, y) * .ofReal (w y ^ p') ∂ν ≤ .ofReal (A * u x ^ p'))
    (second : ∀ᵐ y ∂ν, ∫⁻ x, K (x, y) * .ofReal (u x ^ p) ∂μ ≤ .ofReal (B * w y ^ p))
    {f : Y → ℂ} (hf : MemLp f (.ofReal p) ν) :
    (∀ᵐ x ∂μ, ∫⁻ y, K (x, y) * ‖f y‖ₑ ∂ν < ∞ ∧
      Integrable (fun y => ((K (x, y)).toReal : ℂ) * f y) ν) ∧
    MemLp (fun x => ∫ y, ((K (x, y)).toReal : ℂ) * f y ∂ν) (.ofReal p) μ ∧
    eLpNorm (fun x => ∫ y, ((K (x, y)).toReal : ℂ) * f y ∂ν) (.ofReal p) μ ≤
      .ofReal (A ^ (1 / p') * B ^ (1 / p)) * eLpNorm f (.ofReal p) ν := by
  have conj : p.HolderConjugate p' := Real.holderConjugate_iff.mpr ⟨hp, by simpa using h⟩
  have p0 := conj.pos
  have q0 := conj.symm.pos
  have P0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr p0).ne'
  have Pt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have fm := hf.aestronglyMeasurable
  have key := total hK hu hw u0 w0 hA hB conj first second fm.eNorm
  have ff : ∫⁻ y, ‖f y‖ₑ ^ p ∂ν < ∞ := by
    simpa [ENNReal.toReal_ofReal p0.le] using
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top P0 Pt hf.eLpNorm_lt_top
  have mk (x : X) (y : Y) : ‖((K (x, y)).toReal : ℂ) * f y‖ₑ ≤ K (x, y) * ‖f y‖ₑ := by
    rw [eNorm_mul]
    gcongr
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have joint : AEStronglyMeasurable (fun z : X × Y => ((K z).toReal : ℂ) * f z.2) (μ.prod ν) :=
    (Complex.measurable_ofReal.comp hK.ennreal_toReal).aestronglyMeasurable.mul fm.comp_snd
  have meas := joint.integral_prod_right'
  have inner : AEMeasurable (fun x => ∫⁻ y, K (x, y) * ‖f y‖ₑ ∂ν) μ :=
    (hK.aemeasurable.mul fm.comp_snd.eNorm).lintegral_prod_right'
  have fin := ae_lt_top' (inner.pow_const p)
    (key.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ff)).ne
  have bound : eLpNorm (fun x => ∫ y, ((K (x, y)).toReal : ℂ) * f y ∂ν) (.ofReal p) μ ≤
      .ofReal (A ^ (1 / p') * B ^ (1 / p)) * eLpNorm f (.ofReal p) ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal P0 Pt meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal P0 Pt fm, ENNReal.toReal_ofReal p0.le]
    calc _ ≤ (∫⁻ x, (∫⁻ y, K (x, y) * ‖f y‖ₑ ∂ν) ^ p ∂μ) ^ (1 / p) := by
          gcongr with x
          exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => mk x y)
      _ ≤ (.ofReal (A ^ (p / p') * B) * ∫⁻ y, ‖f y‖ₑ ^ p ∂ν) ^ (1 / p) := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hA _) hB) (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hA _) hB, ← Real.rpow_mul hA,
          show p / p' * (1 / p) = 1 / p' by field_simp]
  refine ⟨?_, (memLp_iff_eLpNorm_of_ne_zero P0).mpr
    (bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)), bound⟩
  filter_upwards [fin] with x hx
  have hx' := (ENNReal.rpow_lt_top_iff_of_pos p0).mp hx
  refine ⟨hx', ?_, (lintegral_mono fun y => mk x y).trans_lt hx'⟩
  exact (Complex.measurable_ofReal.comp
    (hK.comp measurable_prodMk_left).ennreal_toReal).aestronglyMeasurable.mul fm

end Arche.Lessons.Interpolation.SchurTest


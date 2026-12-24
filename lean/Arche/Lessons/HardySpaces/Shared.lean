import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Hardy spaces of the disc: the definitions of `ana.hardy.space` and `ana.hardy.inner-outer`

A function on the open disc `D` is a function `ℂ → ℂ` of which only the values on `D` are used.
The circle is Mathlib's `Circle`. The exponent `p` is in `ℝ≥0∞`, and the norms are in `ℝ≥0∞` too.
-/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces
noncomputable section

instance period : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The open unit disc. -/
def D : Set ℂ := ball 0 1

/-- The length on the circle divided by `2π`: see `integral_m`. -/
def m : Measure Circle :=
  (AddCircle.haarAddCircle : Measure (AddCircle (2 * π))).map AddCircle.homeomorphCircle'

/-- `f_r (ζ) = f (r ζ)`. -/
def dil {E : Type*} (f : ℂ → E) (r : ℝ) (ζ : Circle) : E := f (r * ζ)

/-- The norm `‖f‖_p`, for `0 < p ≤ ∞`: see `hnorm_rpow` and `hnorm_top`. -/
def hnorm (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ := ⨆ r ∈ Ico (0 : ℝ) 1, eLpNorm (dil f r) p m

/-- `f ∈ H^p`. -/
def MemH (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f D ∧ hnorm p f < ∞

/-- The Poisson kernel `P(z, ζ)`. -/
def P (z : ℂ) (ζ : Circle) : ℝ := (1 - ‖z‖ ^ 2) / ‖(ζ : ℂ) - z‖ ^ 2

/-- The kernel `(ζ + z) / (ζ - z)`, whose real part is `P(z, ζ)`. -/
def H (z : ℂ) (ζ : Circle) : ℂ := ((ζ : ℂ) + z) / ((ζ : ℂ) - z)

/-- The Poisson integral `P[g]` of a function on the circle. -/
def PI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Circle → E) (z : ℂ) : E :=
  ∫ ζ, P z ζ • g ζ ∂m

/-- The integral `∫ h dμ` for a complex measure `μ`. -/
def cint (μ : ComplexMeasure Circle) (h : Circle → ℂ) : ℂ :=
  μ.integral h (ContinuousLinearMap.mul ℝ ℂ)

/-- The Poisson integral `P[μ]` of a complex measure on the circle. -/
def PM (μ : ComplexMeasure Circle) (z : ℂ) : ℂ := cint μ fun ζ => (P z ζ : ℂ)

/-- The coefficient `ĝ(n) = ∫ g(ζ) ζ^(-n) dm(ζ)`. -/
def coeff (g : Circle → ℂ) (n : ℤ) : ℂ := ∫ ζ, g ζ * (ζ : ℂ) ^ (-n) ∂m

/-- `f(r ζ) → w` for `r → 1`. -/
def Rad {E : Type*} [TopologicalSpace E] (f : ℂ → E) (ζ : Circle) (w : E) : Prop :=
  Tendsto (fun r : ℝ => dil f r ζ) (𝓝[<] 1) (𝓝 w)

/-- `g` is the function `f^*` of the radial limits of `f`: they exist almost everywhere and
agree with `g` almost everywhere. -/
def IsBdry {E : Type*} [TopologicalSpace E] (f : ℂ → E) (g : Circle → E) : Prop :=
  ∀ᵐ ζ ∂m, Rad f ζ (g ζ)

/-- Inner functions: bounded and holomorphic, with radial limits of absolute value `1` almost
everywhere. -/
def Inner (θ : ℂ → ℂ) : Prop := MemH ∞ θ ∧ ∀ᵐ ζ ∂m, ∃ w, ‖w‖ = 1 ∧ Rad θ ζ w

/-- `c · exp ∫ (ζ + z)/(ζ - z) k(ζ) dm(ζ)`. -/
def outer (c : ℂ) (k : Circle → ℝ) (z : ℂ) : ℂ := c * exp (∫ ζ, H z ζ * (k ζ : ℂ) ∂m)

/-- `F` is an outer function that belongs to `k`. -/
def OuterFor (k : Circle → ℝ) (F : ℂ → ℂ) : Prop :=
  Integrable k m ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn F (outer c k) D

/-- Outer functions. -/
def Outer (F : ℂ → ℂ) : Prop := ∃ k, OuterFor k F

/-! ### The measure -/

lemma mpCircle : MeasurePreserving AddCircle.homeomorphCircle'
    (AddCircle.haarAddCircle : Measure (AddCircle (2 * π))) m :=
  ⟨AddCircle.homeomorphCircle'.continuous.measurable, rfl⟩

instance : IsProbabilityMeasure m :=
  (Measure.isProbabilityMeasure_map_iff mpCircle.measurable.aemeasurable).mpr inferInstance

lemma emb : MeasurableEmbedding AddCircle.homeomorphCircle' :=
  AddCircle.homeomorphCircle'.measurableEmbedding

lemma integral_m_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Circle → E) :
    ∫ ζ, g ζ ∂m = ∫ t, g (AddCircle.homeomorphCircle' t)
      ∂(AddCircle.haarAddCircle : Measure (AddCircle (2 * π))) :=
  (mpCircle.integral_comp emb g).symm

/-- `m` is the length divided by `2π`. -/
lemma integral_m {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Circle → E) :
    ∫ ζ, g ζ ∂m = (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π, g (Circle.exp t) := by
  rw [integral_m_add, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  rfl

lemma integral_m_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E) (r : ℝ) :
    ∫ ζ : Circle, g (r * ζ) ∂m = Real.circleAverage g 0 r := by
  rw [integral_m, Real.circleAverage_def]
  simp [circleMap]

instance : m.IsMulLeftInvariant := by
  refine ⟨fun u => ?_⟩
  obtain ⟨a, rfl⟩ := AddCircle.homeomorphCircle'.surjective u
  rw [m, Measure.map_map (by fun_prop) (by fun_prop)]
  have : (fun x : Circle => AddCircle.homeomorphCircle' a * x) ∘ AddCircle.homeomorphCircle'
      = AddCircle.homeomorphCircle' ∘ (fun t => a + t) := by
    ext t; exact congrArg Subtype.val (Real.Angle.toCircle_add a t).symm
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), map_add_left_eq_self]

lemma integral_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Circle → E)
    (u : Circle) : ∫ ζ, g (u * ζ) ∂m = ∫ ζ, g ζ ∂m := integral_mul_left_eq_self g u

lemma cont_int {E : Type*} [NormedAddCommGroup E] {g : Circle → E} (h : Continuous g)
    (μ : Measure Circle := m) [IsFiniteMeasure μ] : Integrable g μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A continuous function that vanishes almost everywhere vanishes. -/
instance : m.IsOpenPosMeasure := by
  unfold m
  exact AddCircle.homeomorphCircle'.continuous.isOpenPosMeasure_map
    AddCircle.homeomorphCircle'.surjective

/-! ### The Poisson kernel -/

lemma sub_ne {z : ℂ} (hz : z ∈ D) (ζ : Circle) : (ζ : ℂ) - z ≠ 0 := by
  intro h
  have := mem_ball_zero_iff.mp hz
  rw [← sub_eq_zero.mp h, Circle.norm_coe] at this
  exact lt_irrefl _ this

lemma P_eq_poissonKernel (z : ℂ) (ζ : Circle) : P z ζ = poissonKernel 0 z ζ := by
  simp [P, poissonKernel_def]

lemma P_eq_re (z : ℂ) (ζ : Circle) : P z ζ = (H z ζ).re := by
  rw [P_eq_poissonKernel, poissonKernel_eq_re_herglotzRieszKernel]
  simp [H, herglotzRieszKernel_def]

lemma P_pos {z : ℂ} (hz : z ∈ D) (ζ : Circle) : 0 < P z ζ := by
  have h := mem_ball_zero_iff.mp hz
  have := norm_pos_iff.mpr (sub_ne hz ζ)
  have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  exact div_pos (by linarith) (by positivity)

lemma cont_H {z : ℂ} (hz : z ∈ D) : Continuous (H z) :=
  Continuous.div (f := fun ζ : Circle => (ζ : ℂ) + z) (g := fun ζ : Circle => (ζ : ℂ) - z)
    (by fun_prop) (by fun_prop) (sub_ne hz)

lemma cont_P {z : ℂ} (hz : z ∈ D) : Continuous (P z) := by
  rw [show P z = fun ζ => (H z ζ).re from funext (P_eq_re z)]
  exact continuous_re.comp (cont_H hz)

/-- `P(r ξ, ζ) = P(r ζ, ξ)`. -/
lemma P_symm (r : ℝ) (ξ ζ : Circle) : P (r * ξ) ζ = P (r * ζ) ξ := by
  have h : ‖(ζ : ℂ) - r * ξ‖ = ‖(ξ : ℂ) - r * ζ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    have a := Circle.normSq_coe ζ
    have b := Circle.normSq_coe ξ
    rw [normSq_apply] at a b
    simp only [normSq_apply, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul]
    linear_combination (1 - r ^ 2) * a - (1 - r ^ 2) * b
  simp [P, h]

/-! ### The norm -/

lemma mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := by simp [D]
lemma openD : IsOpen D := isOpen_ball

lemma rmem {r : ℝ} (h : r ∈ Ico (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : (r : ℂ) * z ∈ D := by
  rw [mem_D, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.1]
  nlinarith [h.1, h.2, norm_nonneg z]

lemma rcirc {r : ℝ} (h : r ∈ Ico (0 : ℝ) 1) (ζ : Circle) : (r : ℂ) * ζ ∈ D := rmem h (by simp)

lemma cont_dil {E : Type*} [TopologicalSpace E] {f : ℂ → E} (hf : ContinuousOn f D) {r : ℝ}
    (h : r ∈ Ico (0 : ℝ) 1) : Continuous (dil f r) :=
  hf.comp_continuous (by fun_prop) fun ζ => rcirc h ζ

/-- For `0 < p < ∞` the `p`-th power of the norm is the supremum of the means. -/
lemma hnorm_rpow {p : ℝ≥0∞} (h0 : p ≠ 0) (ht : p ≠ ∞) {f : ℂ → ℂ}
    (hf : ContinuousOn f D) :
    hnorm p f ^ p.toReal = ⨆ r ∈ Ico (0 : ℝ) 1, ∫⁻ ζ, ‖dil f r ζ‖ₑ ^ p.toReal ∂m := by
  have pos := ENNReal.toReal_pos h0 ht
  have e := (ENNReal.orderIsoRpow p.toReal pos).map_iSup₂
    (fun (r : ℝ) (_ : r ∈ Ico (0 : ℝ) 1) => eLpNorm (dil f r) p m)
  simp only [ENNReal.orderIsoRpow_apply] at e
  rw [hnorm, e]
  refine iSup_congr fun r => iSup_congr fun hr => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ht (cont_dil hf hr).aestronglyMeasurable, ← ENNReal.rpow_mul,
    one_div_mul_cancel pos.ne', ENNReal.rpow_one]

lemma sup_dil {g : Circle → ℂ} (h : Continuous g) : eLpNorm g ∞ m = ⨆ ζ, ‖g ζ‖ₑ := by
  rw [eLpNorm_exponent_top h.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  apply le_antisymm (essSup_le_of_ae_le _ (ae_of_all _ fun ζ => le_iSup (fun ζ => ‖g ζ‖ₑ) ζ))
  refine iSup_le fun ζ => le_of_not_gt fun lt => ?_
  have o : IsOpen {ξ | essSup (fun ζ => ‖g ζ‖ₑ) m < ‖g ξ‖ₑ} := isOpen_lt continuous_const h.eNorm
  exact (o.measure_pos m ⟨ζ, lt⟩).ne' (by
    simpa [ae_iff] using ENNReal.ae_le_essSup (μ := m) (fun ζ => ‖g ζ‖ₑ))

/-- `‖f‖_∞` is the supremum of `|f|` on the disc. -/
lemma hnorm_top {f : ℂ → ℂ} (hf : ContinuousOn f D) : hnorm ∞ f = ⨆ z ∈ D, ‖f z‖ₑ := by
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rw [sup_dil (cont_dil hf hr)]
    exact iSup_le fun ζ => le_iSup₂_of_le ((r : ℂ) * ζ) (rcirc hr ζ) le_rfl
  · refine iSup₂_le fun z hz => ?_
    refine le_iSup₂_of_le ‖z‖ ⟨norm_nonneg z, mem_D.mp hz⟩ ?_
    rw [sup_dil (cont_dil hf ⟨norm_nonneg z, mem_D.mp hz⟩)]
    refine le_iSup_of_le (Circle.exp (arg z)) (le_of_eq ?_)
    simp [dil, Complex.norm_mul_exp_arg_mul_I]

end
end Arche.Lessons.HardySpaces

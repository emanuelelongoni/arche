import Arche.Lessons.TateThesis.Measure
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Gaussian function at the infinite places

Steps 1 and 2 of nt.tate.dedekind.proof at the infinite places: the function `f_∞` is its own
transform, and its zeta integral is a product of Gamma values.
-/

open Set Filter Topology MeasureTheory NumberField NumberField.mixedEmbedding InfinitePlace
open scoped Classical SchwartzMap RealInnerProductSpace ComplexConjugate
open Arche.Lessons.TateThesis.Infinite Arche.Lessons.TateThesis.IdeleMeasure
open Arche.Lessons.TateThesis.Measure
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.Gaussian

variable {K : Type*} [Field K] [NumberField K]

/-- The factors `1` at the real places and `√2` at the complex ones. -/
def rt : (mixedSpace K)ˣ where
  val := (1, fun _ => (√2 : ℝ))
  inv := (1, fun _ => (√2 : ℝ)⁻¹)
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- The function `f_∞`: the product of `e^{-πx²}` for the real places and of `e^{-2π|x|²}` for the
complex ones. -/
def gK : 𝓢(mixedSpace K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ((mulE rt).trans (euclidean.toMixed K).symm)
    (SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos))

lemma norm_sq_symm (x : mixedSpace K) :
    ‖(euclidean.toMixed K).symm x‖ ^ 2 = ∑ v, x.1 v ^ 2 + ∑ v, ‖x.2 v‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl

lemma gK_eq (x : mixedSpace K) : gK x = Complex.exp (-(Real.pi : ℂ) *
    ((‖(euclidean.toMixed K).symm (rt.1 * x)‖ ^ 2 : ℝ) : ℂ)) := by
  have h : gK x = SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
      ((euclidean.toMixed K).symm (rt.1 * x)) := rfl
  rw [h, SchwartzMap.gaussian_apply, Complex.ofReal_pow]

lemma gK_apply (x : mixedSpace K) : gK x =
    (∏ v, Complex.exp (-Real.pi * (x.1 v : ℂ) ^ 2)) *
      ∏ v, Complex.exp (-(2 * Real.pi) * (‖x.2 v‖ : ℂ) ^ 2) := by
  rw [gK_eq, norm_sq_symm, ← Complex.exp_sum, ← Complex.exp_sum,
    ← Complex.exp_add]
  congr 1
  have h1 (v) : (rt.1 * x : mixedSpace K).1 v = x.1 v := one_mul _
  have h2 (v) : ‖(rt.1 * x : mixedSpace K).2 v‖ ^ 2 = 2 * ‖x.2 v‖ ^ 2 := by
    change ‖((√2 : ℝ) : ℂ) * x.2 v‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]
  simp only [h1, h2]
  push_cast
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

/-- The integral of a product of functions of the components. -/
lemma integral_places (p : {w : InfinitePlace K // w.IsReal} → ℝ → ℂ)
    (q : {w : InfinitePlace K // w.IsComplex} → ℂ → ℂ) :
    ∫ x : mixedSpace K, (∏ v, p v (x.1 v)) * ∏ v, q v (x.2 v) ∂mu K =
      (∏ v, ∫ t, p v t) * ∏ v, (2 * ∫ t, q v t) := by
  rw [mu, integral_smul_measure, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← integral_fintype_prod_volume_eq_prod, ← integral_fintype_prod_volume_eq_prod]
  have h := integral_prod_mul (μ := (volume : Measure ({w : InfinitePlace K // w.IsReal} → ℝ)))
    (ν := (volume : Measure ({w : InfinitePlace K // w.IsComplex} → ℂ)))
    (fun x => ∏ v, p v (x v)) (fun x => ∏ v, q v (x v))
  have h' : ∫ x : mixedSpace K, (∏ v, p v (x.1 v)) * ∏ v, q v (x.2 v) =
    (∫ x : {w : InfinitePlace K // w.IsReal} → ℝ, ∏ v, p v (x v)) *
      ∫ x : {w : InfinitePlace K // w.IsComplex} → ℂ, ∏ v, q v (x v) := h
  rw [h', ← Complex.coe_smul]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat, Complex.ofReal_pow, Complex.ofReal_ofNat,
    smul_eq_mul]
  change (2 : ℂ) ^ Fintype.card _ * _ = _
  ring

/-- `e^{-πx²}` is its own transform. -/
lemma fourier_real (y : ℝ) :
    ∫ x : ℝ, Complex.exp (-Real.pi * (x : ℂ) ^ 2) * Complex.exp (-2 * Real.pi * Complex.I * (x * y : ℝ))
      = Complex.exp (-Real.pi * (y : ℂ) ^ 2) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℝ) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos) (-2 * Real.pi * Complex.I) y
  have h0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e1 : ((-2 * Real.pi * Complex.I) ^ 2 * (‖y‖ : ℂ) ^ 2 / (4 * Real.pi)) =
      -Real.pi * (y : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs, mul_pow, Complex.I_sq]
    push_cast; field_simp; ring
  rw [e1, div_self h0, Complex.one_cpow, one_mul] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change _ * _ = _
  rw [← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
  congr 2

/-- `e^{-2π|x|²}` is its own transform for twice the usual area. -/
lemma fourier_complex (w : ℂ) :
    2 * ∫ x : ℂ, Complex.exp (-(2 * Real.pi) * (‖x‖ : ℂ) ^ 2) *
      Complex.exp (-2 * Real.pi * Complex.I * (2 * (x * w).re : ℝ))
      = Complex.exp (-(2 * Real.pi) * (‖w‖ : ℂ) ^ 2) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (2 * Real.pi : ℂ))
    (by simpa using Real.pi_pos) (-4 * Real.pi * Complex.I) (conj w)
  have h0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e1 : ((-4 * Real.pi * Complex.I) ^ 2 * (‖conj w‖ : ℂ) ^ 2 / (4 * (2 * Real.pi))) =
      -(2 * Real.pi) * (‖w‖ : ℂ) ^ 2 := by
    rw [RCLike.norm_conj, mul_pow, Complex.I_sq]
    field_simp; ring
  have e2 : ((Real.pi : ℂ) / (2 * Real.pi)) ^ ((Module.finrank ℝ ℂ : ℂ) / 2) = 1 / 2 := by
    rw [Complex.finrank_real_complex, Nat.cast_ofNat, div_self two_ne_zero, Complex.cpow_one]
    field_simp
  rw [e1, e2] at h
  have e3 : ∫ x : ℂ, Complex.exp (-(2 * Real.pi) * (‖x‖ : ℂ) ^ 2) *
      Complex.exp (-2 * Real.pi * Complex.I * (2 * (x * w).re : ℝ)) =
      1 / 2 * Complex.exp (-(2 * Real.pi) * (‖w‖ : ℂ) ^ 2) := by
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change _ * _ = _
    rw [← Complex.exp_add]
    congr 2
    rw [Complex.inner, Complex.conj_conj]
    push_cast; ring
  rw [e3]; ring

/-- Step 1. The function `f_∞` is its own transform. -/
theorem F_gK : F (gK (K := K)) = gK := by
  ext y
  rw [F_apply, gK_apply y]
  have h (x : mixedSpace K) : gK x * chi (x * y) =
      (∏ v, Complex.exp (-Real.pi * (x.1 v : ℂ) ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * (x.1 v * y.1 v : ℝ))) *
      ∏ v, Complex.exp (-(2 * Real.pi) * (‖x.2 v‖ : ℂ) ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * (2 * (x.2 v * y.2 v).re : ℝ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_mul_mul_comm, ← gK_apply]
    congr 1
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, chi, T]
    congr 1
    rw [Complex.ofReal_add, mul_add, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum,
      Finset.mul_sum]
    rfl
  simp only [h]
  refine (integral_places (fun v t => Complex.exp (-Real.pi * (t : ℂ) ^ 2) *
      Complex.exp (-2 * Real.pi * Complex.I * (t * y.1 v : ℝ)))
    (fun v t => Complex.exp (-(2 * Real.pi) * (‖t‖ : ℂ) ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * (2 * (t * y.2 v).re : ℝ)))).trans ?_
  simp only [fourier_real, fourier_complex]

end Arche.Lessons.TateThesis.Gaussian

import Arche.Lessons.TateThesis.Gaussian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Gamma factors

Step 2 of nt.tate.dedekind.proof at the infinite places: one Gamma factor for each place.
-/

open Set Filter Topology MeasureTheory NumberField NumberField.mixedEmbedding InfinitePlace
open scoped Classical SchwartzMap
open Arche.Lessons.TateThesis.Infinite Arche.Lessons.TateThesis.IdeleMeasure
open Arche.Lessons.TateThesis.Measure Arche.Lessons.TateThesis.Gaussian
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.GammaFactors

variable {K : Type*} [Field K] [NumberField K]

/-- The factor `G₁(s) = π^{-s/2} Γ(s/2)` of a real place. -/
def G₁ (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)

/-- The factor `G₂(s) = (2π)^{1-s} Γ(s)` of a complex place. -/
def G₂ (s : ℂ) : ℂ := (2 * Real.pi : ℂ) ^ (1 - s) * Complex.Gamma s

lemma sq_cpow {t : ℝ} (h0 : 0 < t) (s : ℂ) :
    (t : ℂ) ^ (2 * s - 1) = t * ((t ^ 2 : ℝ) : ℂ) ^ (s - 1) := by
  have h2 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  rw [sq, Complex.ofReal_mul, Complex.ofReal_mul_cpow h0.le]
  conv_rhs => rw [← Complex.cpow_one (t : ℂ)]
  simp only [Complex.cpow_one]
  nth_rewrite 2 [← Complex.cpow_one (t : ℂ)]
  rw [← Complex.cpow_add _ _ h2, ← Complex.cpow_add _ _ h2]
  congr 1; ring

/-- The substitution `w = b x²` in the integral for the Gamma function. -/
lemma gauss_mellin {b : ℝ} (hb : 0 < b) {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-b * (t : ℂ) ^ 2) * (t : ℂ) ^ (2 * a - 1) =
      1 / 2 * ((1 / b : ℂ) ^ a * Complex.Gamma a) := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := a) (r := b) ha (by simpa using hb)
  have h1 := integral_comp_rpow_Ioi_of_pos (E := ℂ)
    (g := fun t : ℝ => (t : ℂ) ^ (a - 1) * Complex.exp (-(b * t))) (p := 2) two_pos
  rw [← h, ← h1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have h0 : (0 : ℝ) < t := ht
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Complex.real_smul,
    sq_cpow h0, neg_mul]
  push_cast
  ring

/-- The integral for a real place. -/
lemma real_factor {s : ℂ} (hs : 0 < s.re) :
    ∫ t : ℝ, Complex.exp (-Real.pi * (t : ℂ) ^ 2) * ((|t| : ℝ) : ℂ) ^ (s - 1) = G₁ s := by
  have h := integral_fun_norm_addHaar (volume : Measure ℝ) (fun t : ℝ =>
    Complex.exp (-Real.pi * (t : ℂ) ^ 2) * (t : ℂ) ^ (s - 1))
  have e : ∀ t : ℝ, ((‖t‖ : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := fun t => by
    rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  have v : (volume : Measure ℝ).real (Metric.ball 0 1) = 2 := by
    simp [Measure.real, Real.volume_ball]
  simp only [e, v, Module.finrank_self, Nat.sub_self, pow_zero, one_smul] at h
  simp only [Real.norm_eq_abs] at h
  have h1 := gauss_mellin Real.pi_pos (a := s / 2) (by simpa using hs)
  rw [mul_div_cancel₀ _ two_ne_zero] at h1
  rw [h, h1, G₁, neg_div, Complex.cpow_neg, one_div (Real.pi : ℂ), Complex.inv_cpow]
  · rw [Complex.real_smul]; push_cast; ring
  · rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne

/-- The integral for a complex place. -/
lemma complex_factor {s : ℂ} (hs : 0 < s.re) :
    2 * ∫ z : ℂ, Complex.exp (-(2 * Real.pi) * (‖z‖ : ℂ) ^ 2) * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - 1) =
      G₂ s := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) (fun t : ℝ =>
    Complex.exp (-(2 * Real.pi) * (t : ℂ) ^ 2) * ((t ^ 2 : ℝ) : ℂ) ^ (s - 1))
  have e : ∫ t in Ioi (0 : ℝ), t ^ (Module.finrank ℝ ℂ - 1) •
      (Complex.exp (-(2 * Real.pi) * (t : ℂ) ^ 2) * ((t ^ 2 : ℝ) : ℂ) ^ (s - 1)) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(2 * Real.pi : ℝ) * (t : ℂ) ^ 2) * (t : ℂ) ^ (2 * s - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h0 : (0 : ℝ) < t := ht
    rw [Complex.finrank_real_complex, Complex.real_smul, sq_cpow h0]
    push_cast; ring
  have p2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have p3 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast p2.ne'
  have v : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [h, e, gauss_mellin p2 hs, v, Complex.finrank_real_complex, G₂, Complex.cpow_sub _ _ p3,
    Complex.cpow_one, one_div ((2 * Real.pi : ℝ) : ℂ), Complex.inv_cpow]
  · simp only [nsmul_eq_mul, Complex.real_smul]
    push_cast; ring
  · rw [Complex.arg_ofReal_of_nonneg p2.le]; exact Real.pi_pos.ne

/-- Integrals over `K_∞^×` as integrals over `K_∞`. -/
lemma integral_muE (G : mixedSpace K → ℂ) :
    ∫ c : Ei K, G c.1 ∂muE K = ∫ x, ((mixedEmbedding.norm x)⁻¹ : ℝ) * G x ∂mu K := by
  have h1 := measurable_val.integral_map (μ := muE K) G
  have h0 : ((mu K).withDensity fun x => ENNReal.ofReal (mixedEmbedding.norm x)⁻¹)
      (range (Units.val : Ei K → mixedSpace K))ᶜ = 0 := by
    rw [withDensity_apply _ measurable_val.measurableSet_range.compl]
    refine (setLIntegral_congr_fun measurable_val.measurableSet_range.compl fun x hx => ?_).trans
      lintegral_zero
    have : mixedEmbedding.norm x = 0 := by
      by_contra h; exact hx (isUnit_of_norm_ne_zero h)
    simp [this]
  rw [← h1, muE, measurable_val.map_comap, Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact h0),
    integral_withDensity_eq_integral_toReal_smul measurable_dens
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (mixedEmbedding.norm_nonneg x)), Complex.real_smul]

lemma prod_cpow {ι : Type*} (t : Finset ι) (a : ι → ℝ) (h : ∀ i, 0 ≤ a i) (s : ℂ) :
    ((∏ i ∈ t, a i : ℝ) : ℂ) ^ s = ∏ i ∈ t, (a i : ℂ) ^ s := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (h i), ih]

/-- Step 2. The integral over `K_∞^×` is the product of the factors of the places. -/
theorem integral_gK {s : ℂ} (hs : 1 < s.re) :
    ∫ c : Ei K, gK c.1 * (nE c : ℂ) ^ s ∂muE K = G₁ s ^ r₁ K * G₂ s ^ r₂ K := by
  have s1 : s - 1 ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, Complex.one_re] at hs; exact lt_irrefl _ hs
  have h0 : 0 < s.re := by linarith
  refine (integral_muE fun x => gK x * (mixedEmbedding.norm x : ℂ) ^ s).trans ?_
  have h (x : mixedSpace K) : (((mixedEmbedding.norm x)⁻¹ : ℝ) : ℂ) *
      (gK x * (mixedEmbedding.norm x : ℂ) ^ s) =
      (∏ v, Complex.exp (-Real.pi * (x.1 v : ℂ) ^ 2) * ((|x.1 v| : ℝ) : ℂ) ^ (s - 1)) *
      ∏ v, Complex.exp (-(2 * Real.pi) * (‖x.2 v‖ : ℂ) ^ 2) *
        ((‖x.2 v‖ ^ 2 : ℝ) : ℂ) ^ (s - 1) := by
    have e : (((mixedEmbedding.norm x)⁻¹ : ℝ) : ℂ) * (mixedEmbedding.norm x : ℂ) ^ s =
        (mixedEmbedding.norm x : ℂ) ^ (s - 1) := by
      by_cases hx : mixedEmbedding.norm x = 0
      · rw [hx, Complex.ofReal_zero, Complex.zero_cpow s1]; simp
      · rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 hx), Complex.cpow_one, Complex.ofReal_inv, div_eq_inv_mul]
    rw [mul_left_comm, e, Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_mul_mul_comm,
      ← gK_apply, norm_eq_prods, Complex.ofReal_mul, Complex.ofReal_mul_cpow
      (Finset.prod_nonneg fun v _ => abs_nonneg _), prod_cpow _ _ (fun v => abs_nonneg _),
      prod_cpow _ _ (fun v => sq_nonneg _)]
  simp only [h]
  refine (integral_places (K := K)
    (fun _ t => Complex.exp (-Real.pi * (t : ℂ) ^ 2) * ((|t| : ℝ) : ℂ) ^ (s - 1))
    (fun _ z => Complex.exp (-(2 * Real.pi) * (‖z‖ : ℂ) ^ 2) *
      ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s - 1))).trans ?_
  rw [real_factor h0, complex_factor h0, Finset.prod_const, Finset.prod_const, Finset.card_univ,
    Finset.card_univ]

end Arche.Lessons.TateThesis.GammaFactors

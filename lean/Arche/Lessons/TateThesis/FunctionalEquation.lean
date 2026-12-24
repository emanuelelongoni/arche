import Arche.Lessons.TateThesis.Measure
import Arche.Lessons.TateThesis.Poisson
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Tate's functional equation

nt.tate.functional-equation.proof. The variable `t > 0` is written as `t = e^r`, so that `dt / t`
is `dr`, `t ≥ 1` is `r ≥ 0` and `1 / t` is `-r`.
-/

open Set Filter Topology MeasureTheory IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped Classical RestrictedProduct NumberField.AdeleRing nonZeroDivisors SchwartzMap Pointwise
open Arche.Lessons.Adeles.Shared Arche.Lessons.TateThesis.Shared
open Arche.Lessons.TateThesis.Infinite
open Arche.Lessons.TateThesis.Transform Arche.Lessons.TateThesis.FiniteIdeles
open Arche.Lessons.TateThesis.IdeleMeasure Arche.Lessons.TateThesis.NormOne
open Arche.Lessons.TateThesis.Fundamental Arche.Lessons.TateThesis.Measure
open Arche.Lessons.TateThesis.Poisson
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.FunctionalEquation

variable {K : Type*} [Field K] [NumberField K]

/-- The integral `z_t(f)` over `J^1` for `t = e^r`. -/
def z (f : 𝔸[K] → ℂ) (r : ℝ) : ℂ := ∫ b : J1 K, f (b.1 * iJ r).1 ∂db K

lemma continuous_S {f : 𝔸[K] → ℂ} (hf : f ∈ S K) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, φ, h, rfl⟩ := hf
    exact (g.continuous.comp (continuous_inf'.comp continuous_fst)).mul
      ((IsLC.continuous h).comp continuous_snd)
  | zero => exact continuous_const
  | add f g _ _ h1 h2 => exact h1.add h2
  | smul c f _ h => exact h.const_smul c

lemma continuous_shift {f : 𝔸[K] → ℂ} (hf : f ∈ S K) (r : ℝ) :
    Continuous fun b : J1 K => f (b.1 * iJ r).1 :=
  (continuous_S hf).comp (Units.continuous_val.comp (continuous_subtypeVal.mul continuous_const))

/-- `t^s` for `t = e^r`. -/
abbrev pw (s : ℂ) (r : ℝ) : ℂ := Complex.exp (s * r)

lemma cpow_exp (r : ℝ) (s : ℂ) : ((Real.exp r : ℝ) : ℂ) ^ s = pw s r := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos r).ne'),
    ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp, mul_comm]

lemma norm_pw (s : ℂ) (r : ℝ) : ‖pw s r‖ = Real.exp (s.re * r) := by
  rw [Complex.norm_exp]; simp

lemma continuous_pw (s : ℂ) : Continuous (pw s) := by unfold pw; fun_prop

/-! ### Fubini's theorem -/

/-- Integrals over `J` as integrals over `J^1 × ℝ`. -/
lemma pull {G : 𝔸[K]ˣ → ℂ} (hG : Integrable G (muJ K)) :
    Integrable (fun p : J1 K × ℝ => G (p.1.1 * iJ p.2)) ((db K).prod volume) ∧
      ∫ a, G a ∂muJ K = ∫ p : J1 K × ℝ, G (p.1.1 * iJ p.2) ∂(db K).prod volume := by
  have m := (measurable_mulJ (K := K)).aemeasurable (μ := (db K).prod volume)
  have h : Integrable G (((db K).prod volume).map fun p => p.1.1 * iJ p.2) := by
    rw [map_db]; exact hG
  exact ⟨(integrable_map_measure h.aestronglyMeasurable m).1 h, by
    rw [← integral_map m h.aestronglyMeasurable, map_db]⟩

lemma zint_shift (f : 𝔸[K] → ℂ) (s : ℂ) (b : J1 K) (r : ℝ) :
    zint f s (b.1 * iJ r) = f (b.1 * iJ r).1 * pw s r := by
  rw [zint, map_mul, mem_J1.1 b.2, one_mul, ideleAbs_iJ, cpow_exp]

lemma integrable_prod {f : 𝔸[K] → ℂ} (hf : f ∈ S K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun p : J1 K × ℝ => f (p.1.1 * iJ p.2).1 * pw s p.2) ((db K).prod volume) := by
  have h := (pull (integrable_zint hf hs)).1
  simpa only [zint_shift] using h

lemma fubini_z {f : 𝔸[K] → ℂ} (hf : f ∈ S K) {s : ℂ} (hs : 1 < s.re) :
    (∀ᵐ r : ℝ, Integrable (fun b : J1 K => f (b.1 * iJ r).1) (db K)) ∧
      Integrable (fun r : ℝ => z f r * pw s r) ∧
      ∫ p : J1 K × ℝ, f (p.1.1 * iJ p.2).1 * pw s p.2 ∂(db K).prod volume =
        ∫ r : ℝ, z f r * pw s r := by
  have h0 : ∀ r, pw s r ≠ 0 := fun r => Complex.exp_ne_zero _
  have h1 := integrable_prod hf hs
  have h := fubini (α := J1 K) (μ := db K) (G := fun b r => f (b.1 * iJ r).1) (e := pw s) h0 h1
  exact h

/-- For almost all `t` the integral `z_t(f)` converges absolutely. -/
lemma integrable_slice {f : 𝔸[K] → ℂ} (hf : f ∈ S K) :
    ∀ᵐ r : ℝ, Integrable (fun b : J1 K => f (b.1 * iJ r).1) (db K) :=
  (fubini_z hf (s := 2) (by norm_num)).1

lemma integrable_z {f : 𝔸[K] → ℂ} (hf : f ∈ S K) {s : ℂ} (hs : 1 < s.re) :
    Integrable fun r : ℝ => z f r * pw s r := (fubini_z hf hs).2.1

/-- `Z(f, s)` is the integral of `z_t(f) t^s dt / t`. -/
lemma zeta_eq_z {f : 𝔸[K] → ℂ} (hf : f ∈ S K) {s : ℂ} (hs : 1 < s.re) :
    ∫ a, zint f s a ∂muJ K = ∫ r : ℝ, z f r * pw s r := by
  rw [(pull (integrable_zint hf hs)).2]
  simp only [zint_shift]
  exact (fubini_z hf hs).2.2

/-! ### Steps 1 and 2 -/

/-- The function `b ↦ f(b ι(e^r))`. -/
def sh (f : 𝔸[K] → ℂ) (r : ℝ) (b : J1 K) : ℂ := f (b.1 * iJ r).1

/-- The sum over `K^×` for the idele `b ι(e^r)`. -/
def sumU (f : 𝔸[K] → ℂ) (r : ℝ) (b : J1 K) : ℂ := ∑' x : Kˣ, sh f r (pJ x * b)

lemma shift_eq (x : Kˣ) (b : J1 K) (r : ℝ) :
    ((pJ x * b).1 * iJ r : 𝔸[K]ˣ).1 = (b.1 * iJ r).1 * ad (x : K) := by
  have : ((pJ x * b).1 * iJ r : 𝔸[K]ˣ) = (b.1 * iJ r) * principal x := by
    change principal x * b.1 * iJ r = _
    rw [mul_assoc, mul_comm]
  rw [this]; rfl

lemma summable_units {f : 𝔸[K] → ℂ} (hf : f ∈ S K) (r : ℝ) (b : J1 K) :
    Summable fun x : Kˣ => ‖sh f r (pJ x * b)‖ := by
  simp only [sh, shift_eq]
  exact (summable_idele hf (b.1 * iJ r)).comp_injective Units.val_injective

/-- Step 1. `z_t(f)` is the integral over a fundamental set of the sum over `K^×`. -/
theorem unfold_z {f : 𝔸[K] → ℂ} (hf : f ∈ S K) {F : Set (J1 K)} (hF : IsFund pJ F) {r : ℝ}
    (hr : Integrable (fun b : J1 K => f (b.1 * iJ r).1) (db K)) :
    IntegrableOn (sumU f r) F (db K) ∧ ∫ b in F, sumU f r b ∂db K = z f r :=
  hF.integral (g := sh f r) hr (continuous_shift hf r).measurable (summable_units hf r)

lemma tsum_field {g : K → ℂ} (hg : Summable g) : ∑' x : K, g x = g 0 + ∑' x : Kˣ, g x := by
  rw [← hg.sum_add_tsum_subtype_compl {0}, Finset.sum_singleton]
  congr 1
  let e : Kˣ ≃ {x : K // x ∉ ({0} : Finset K)} :=
    unitsEquivNeZero.trans (Equiv.subtypeEquivRight fun x => by simp)
  exact (e.tsum_eq fun x => g x.1).symm

/-- Poisson's formula for the idele `b ι(e^r)`. -/
lemma poisson_b {f : 𝔸[K] → ℂ} (hf : f ∈ S K) (r : ℝ) (b : J1 K) :
    f 0 + sumU f r b = (Real.exp (-r) : ℂ) * (hatA f 0 + sumU (hatA f) (-r) b⁻¹) := by
  have hf' := (hatA_mem hf).1
  have h1 := tsum_field (summable_idele hf (b.1 * iJ r)).of_norm
  have h2 := tsum_field (summable_idele hf' (b.1 * iJ r)⁻¹).of_norm
  have h3 := poisson_idele hf (b.1 * iJ r)
  rw [h1, h2, map_mul, mem_J1.1 b.2, one_mul, ideleAbs_iJ, ← Real.exp_neg] at h3
  have a0 : ad (0 : K) = 0 := map_zero _
  have e : ((b.1 * iJ r)⁻¹ : 𝔸[K]ˣ) = (b⁻¹).1 * iJ (-r) := by
    rw [mul_inv, iJ_neg]; rfl
  simp only [a0, mul_zero, e, ← shift_eq] at h3
  change f 0 + ∑' x : Kˣ, f ((pJ x * b).1 * iJ r).1 = _
  exact h3

/-- Step 2. `z_t(f) + κ f(0) = t⁻¹ (z_{1/t}(f̂) + κ f̂(0))` for almost all `t`. -/
theorem reflect {f : 𝔸[K] → ℂ} (hf : f ∈ S K) :
    ∀ᵐ r : ℝ, z f r + kappa K * f 0 =
      (Real.exp (-r) : ℂ) * (z (hatA f) (-r) + kappa K * hatA f 0) := by
  have hf' := (hatA_mem hf).1
  have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (integrable_slice hf')
  filter_upwards [integrable_slice hf, h2] with r h1 h2
  have hF := isFund_FF (K := K)
  obtain ⟨i1, e1⟩ := unfold_z hf hF h1
  obtain ⟨i2, e2⟩ := unfold_z hf' hF.inv h2
  have fin : IsFiniteMeasure ((db K).restrict (FF K)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 FF_ne_top⟩
  have me : MeasurableEmbedding (Inv.inv : J1 K → J1 K) := (MeasurableEquiv.inv _).measurableEmbedding
  have mp : MeasurePreserving (Inv.inv : J1 K → J1 K) (db K) (db K) := ⟨measurable_inv, inv_db⟩
  have i3 : IntegrableOn (fun b => sumU (hatA f) (-r) b⁻¹) (FF K) (db K) := by
    have := (mp.integrableOn_comp_preimage me (s := (FF K)⁻¹) (f := sumU (hatA f) (-r))).2 i2
    have e0 : (Inv.inv ⁻¹' (FF K)⁻¹ : Set (J1 K)) = FF K := by ext b; simp
    rwa [e0] at this
  have e3 : ∫ b in FF K, sumU (hatA f) (-r) b⁻¹ ∂db K = z (hatA f) (-r) := by
    have := mp.setIntegral_preimage_emb me (sumU (hatA f) (-r)) (FF K)⁻¹
    have e0 : (Inv.inv ⁻¹' (FF K)⁻¹ : Set (J1 K)) = FF K := by ext b; simp
    rwa [e2, e0] at this
  have c (w : ℂ) : ∫ _ in FF K, w ∂db K = kappa K * w := by
    rw [setIntegral_const, Complex.real_smul]; rfl
  have h := congrArg (fun k : J1 K → ℂ => ∫ b in FF K, k b ∂db K) (funext (poisson_b hf r))
  rw [integral_add (integrable_const _) i1, integral_const_mul,
    integral_add (integrable_const _) i3, c, c, e1, e3] at h
  rw [add_comm, h, add_comm (z (hatA f) (-r))]

/-! ### Step 3. The integral over large absolute values -/

/-- The integral of `z_t(f) t^s dt / t` over `t ≥ 1`. -/
def E (f : 𝔸[K] → ℂ) (s : ℂ) : ℂ := ∫ r in Ioi (0 : ℝ), z f r * pw s r

lemma differentiable_half {w : ℝ → ℂ} (hw : ∀ s : ℂ, 1 < s.re → Integrable fun r => w r * pw s r) :
    (∀ s : ℂ, IntegrableOn (fun r => w r * pw s r) (Ioi 0)) ∧
      Differentiable ℂ fun s => ∫ r in Ioi (0 : ℝ), w r * pw s r := by
  have mw : AEStronglyMeasurable w := by
    refine ((hw 2 (by norm_num)).aestronglyMeasurable.mul
      (continuous_pw (-2)).aestronglyMeasurable).congr (Eventually.of_forall fun r => ?_)
    change w r * pw 2 r * pw (-2) r = w r
    rw [mul_assoc, ← Complex.exp_add]
    simp
  have m (s : ℂ) : AEStronglyMeasurable (fun r => w r * pw s r) (volume.restrict (Ioi 0)) :=
    (mw.mul (continuous_pw s).aestronglyMeasurable).restrict
  have int (s : ℂ) : IntegrableOn (fun r => w r * pw s r) (Ioi 0) := by
    refine (hw ((|s.re| + 2 : ℝ) : ℂ) (by
      rw [Complex.ofReal_re]; linarith [abs_nonneg s.re])).norm.integrableOn.mono' (m s) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    rw [norm_mul, norm_mul, norm_pw, norm_pw, Complex.ofReal_re]
    have h0 : (0 : ℝ) < r := hr
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    nlinarith [le_abs_self s.re]
  refine ⟨int, fun s₀ => ?_⟩
  let σ : ℝ := |s₀.re| + 2
  have hσ : 1 < (((σ : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; change 1 < |s₀.re| + 2; linarith [abs_nonneg s₀.re]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F' := fun s r => w r * (pw s r * r)) (bound := fun r => ‖w r * pw σ r‖)
    (Metric.ball_mem_nhds s₀ one_pos) (Eventually.of_forall m) (int s₀) ?_ ?_
    (hw _ hσ).norm.integrableOn ?_).2.differentiableAt
  · exact (mw.mul ((continuous_pw s₀).mul Complex.continuous_ofReal).aestronglyMeasurable).restrict
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr s hs => ?_)
    have h0 : (0 : ℝ) < r := hr
    rw [norm_mul, norm_mul, norm_mul, norm_pw, norm_pw, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : s.re ≤ |s₀.re| + 1 := by
      have := (Complex.abs_re_le_norm (s - s₀)).trans (mem_ball_iff_norm.1 hs).le
      rw [Complex.sub_re] at this
      linarith [le_abs_self (s.re - s₀.re), le_abs_self s₀.re]
    calc Real.exp (s.re * r) * r ≤ Real.exp ((|s₀.re| + 1) * r) * Real.exp r := by
          refine mul_le_mul (Real.exp_le_exp.2 (by gcongr)) ?_ h0.le (Real.exp_pos _).le
          linarith [Real.add_one_le_exp r]
      _ = Real.exp (σ * r) := by rw [← Real.exp_add]; congr 1; ring
  · refine Eventually.of_forall fun r s _ => ?_
    have h : HasDerivAt (fun s : ℂ => s * (r : ℂ)) r s := by
      simpa using (hasDerivAt_id s).mul_const (r : ℂ)
    exact h.cexp.const_mul (w r)

/-- Step 3. This integral is holomorphic on `ℂ`. -/
theorem differentiable_E {f : 𝔸[K] → ℂ} (hf : f ∈ S K) : Differentiable ℂ (E f) :=
  (differentiable_half fun _ hs => integrable_z hf hs).2

/-! ### Step 4. The continuation -/

/-- The continuation of `Z(f, s)`. -/
def Zc (f : 𝔸[K] → ℂ) (s : ℂ) : ℂ :=
  kappa K * (hatA f 0 / (s - 1) - f 0 / s) + (E f s + E (hatA f) (1 - s))

lemma integral_pw {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (pw s) (Iic 0) ∧ ∫ r in Iic (0 : ℝ), pw s r = 1 / s := by
  refine ⟨integrableOn_exp_mul_complex_Iic hs 0, ?_⟩
  rw [integral_exp_mul_complex_Iic hs 0]; simp

/-- Step 4. The formula for `Re s > 1`. -/
theorem Zc_eq {f : 𝔸[K] → ℂ} (hf : f ∈ S K) {s : ℂ} (hs : 1 < s.re) :
    Zc f s = ∫ a, zint f s a ∂muJ K := by
  have hf' := (hatA_mem hf).1
  have hi := integrable_z hf hs
  have h1 : ∫ r : ℝ, z f r * pw s r = (∫ r in Iic (0 : ℝ), z f r * pw s r) + E f s := by
    rw [E, ← integral_add_compl measurableSet_Iic hi, compl_Iic]
  obtain ⟨i1, e1⟩ := integral_pw (s := s) (by linarith)
  obtain ⟨i2, e2⟩ := integral_pw (s := s - 1) (by simpa using hs)
  let g : ℝ → ℂ := fun r => z (hatA f) r * pw (1 - s) r
  have ig : IntegrableOn g (Ioi 0) := (differentiable_half fun _ hs => integrable_z hf' hs).1 _
  have ig' : IntegrableOn (fun r => g (-r)) (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have := ig
    rw [show (0 : ℝ) = -0 by simp] at this
    exact this.comp_neg_Iio
  have eg : ∫ r in Iic (0 : ℝ), g (-r) = E (hatA f) (1 - s) := by
    rw [integral_comp_neg_Iic, neg_zero]; rfl
  have h2 : ∫ r in Iic (0 : ℝ), z f r * pw s r = ∫ r in Iic (0 : ℝ),
      (g (-r) + (kappa K * hatA f 0) * pw (s - 1) r - (kappa K * f 0) * pw s r) := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [reflect hf] with r hr
    have e3 : (Real.exp (-r) : ℂ) * pw s r = pw (s - 1) r := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have e4 : pw (1 - s) (-r) = pw (s - 1) r := by
      change Complex.exp _ = Complex.exp _; congr 1; push_cast; ring
    change _ = z (hatA f) (-r) * pw (1 - s) (-r) + _ - _
    rw [e4, ← e3, eq_sub_iff_add_eq, ← add_mul, hr]
    ring
  have h3 : IntegrableOn (fun r : ℝ => (kappa K * hatA f 0) * pw (s - 1) r) (Iic 0) :=
    i2.const_mul _
  have h4 : IntegrableOn (fun r : ℝ => (kappa K * f 0) * pw s r) (Iic 0) := i1.const_mul _
  rw [zeta_eq_z hf hs, h1, h2, integral_sub (f := fun r => g (-r) + (kappa K * hatA f 0) * pw (s - 1) r) (ig'.add h3) h4, integral_add ig' h3, eg,
    integral_const_mul, integral_const_mul, e1, e2, Zc]
  ring

/-! ### Step 5. The functional equation -/

lemma z_neg {f : 𝔸[K] → ℂ} (r : ℝ) : z (fun x => f (-x)) r = z f r := by
  have h := integral_mul_left_eq_self (μ := db K) (fun b : J1 K => f (b.1 * iJ r).1) (pJ (-1))
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  change f (-(b.1 * iJ r).1) = f ((pJ (-1) * b).1 * iJ r).1
  rw [shift_eq, Units.val_neg, Units.val_one, ad, map_neg, map_one, mul_neg_one]

/-- Step 5. `Z(f, s) = Z(f̂, 1 - s)`. -/
theorem Zc_symm {f : 𝔸[K] → ℂ} (hf : f ∈ S K) (s : ℂ) : Zc f s = Zc (hatA f) (1 - s) := by
  have h := (hatA_mem hf).2
  have h1 : E (hatA (hatA f)) = E f := by
    funext s
    rw [E, E, h]
    simp only [z_neg]
  have h2 : hatA (hatA f) 0 = f 0 := by rw [h]; exact congrArg f neg_zero
  rw [Zc, Zc, h1, h2, show 1 - s - 1 = -s by ring, show 1 - (1 - s) = s by ring,
    show 1 - s = -(s - 1) by ring, div_neg, div_neg]
  ring

lemma differentiable_rest {f : 𝔸[K] → ℂ} (hf : f ∈ S K) :
    Differentiable ℂ fun s => E f s + E (hatA f) (1 - s) :=
  (differentiable_E hf).add ((differentiable_E (hatA_mem hf).1).comp
    ((differentiable_const 1).sub differentiable_id))

/-- nt.tate.functional-equation.proof. The function `Zc f` is meromorphic on `ℂ` and agrees with
the zeta integral for `Re s > 1`; it differs from `κ (f̂(0) / (s - 1) - f(0) / s)` by a holomorphic
function; and `Z(f, s) = Z(f̂, 1 - s)`. -/
theorem functional_equation (K : Type*) [Field K] [NumberField K] (f : 𝔸[K] → ℂ) (hf : f ∈ S K) :
    MeromorphicOn (Zc f) univ ∧
    (∀ s : ℂ, 1 < s.re → Zc f s = ∫ a : 𝔸[K]ˣ, f a.1 * (ideleAbs a : ℂ) ^ s ∂muJ K) ∧
    (0 < kappa K ∧
      Differentiable ℂ fun s => Zc f s - kappa K * (hatA f 0 / (s - 1) - f 0 / s)) ∧
    hatA f ∈ S K ∧ ∀ s : ℂ, Zc f s = Zc (hatA f) (1 - s) := by
  refine ⟨fun s _ => ?_, fun s hs => Zc_eq hf hs, ⟨kappa_pos, ?_⟩, (hatA_mem hf).1, Zc_symm hf⟩
  · have h1 : MeromorphicAt (fun s : ℂ => s) s := analyticAt_id.meromorphicAt
    have h2 : MeromorphicAt (fun s => E f s + E (hatA f) (1 - s)) s :=
      ((differentiable_rest hf).analyticAt s).meromorphicAt
    exact ((MeromorphicAt.const _ s).mul (((MeromorphicAt.const _ s).div
      (h1.sub (MeromorphicAt.const 1 s))).sub ((MeromorphicAt.const _ s).div h1))).add h2
  · have e : (fun s => Zc f s - kappa K * (hatA f 0 / (s - 1) - f 0 / s)) =
        fun s => E f s + E (hatA f) (1 - s) := funext fun s => by rw [Zc]; ring
    rw [e]; exact differentiable_rest hf

end Arche.Lessons.TateThesis.FunctionalEquation

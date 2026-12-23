import Mathlib
import Arche.Lessons.LimitTheorems.Weak
import Arche.Lessons.LimitTheorems.CltReplacement
import Arche.Lessons.CentralLimit.Standardise
import Arche.Lessons.CentralLimit.Stein
import Arche.Lessons.CentralLimit.Shared

open MeasureTheory ProbabilityTheory Filter Set Topology
open Arche.Lessons.LimitTheorems
open Arche.Lessons.LimitTheorems.CltReplacement (avg S)
open Arche.Lessons.CentralLimit.Shared
open Arche.Lessons.CentralLimit.Stein (G Sol)
noncomputable section
namespace Arche.Lessons.CentralLimit.CltStein

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The bound for the mean of a difference of two values of `f'`. -/
def K (c L y : ℝ) := min (4*c) (|y| * (4*c+L))

lemma K_meas (c L : ℝ) : Measurable (K c L) := by unfold K; fun_prop

lemma K_nonneg {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (y : ℝ) : 0 ≤ K c L y :=
  le_min (by positivity) (by positivity)

/-- Step 1: the solution of Stein's equation for `h = g`, with `S` in place of `x`. -/
lemma equation {g : ℝ → ℝ} (hg : Continuous g) {c L : ℝ} (hc : ∀ x, |g x - ∫ y, g y ∂G| ≤ c)
    (hL : ∀ x y, |g x - g y| ≤ L * |x-y|) {T : Ω → ℝ} (mT : Measurable T) :
    ∃ f, ContDiff ℝ 1 f ∧ (∀ x, |f x| ≤ 2*c) ∧ (∀ x, |deriv f x| ≤ 2*c) ∧
      (∫ ω, g (T ω) ∂P) - (∫ x, g x ∂G) = (∫ ω, (deriv f (T ω) - T ω * f (T ω)) ∂P) ∧
      ∀ x y, |deriv f (x+y) - deriv f x| ≤ |y| * (2*c + 2*c*|x| + L) := by
  obtain ⟨⟨f,sf,_⟩,b,l,_⟩ := Stein.stein.{0} hg hc
  refine ⟨f,sf.2.1,fun x => (b f sf x).1,fun x => (b f sf x).2.2,
    meanEquation hg hc sf mT,l f sf L hL⟩

/-- Steps 2 and 3: one summand is left out, and the mean over the others is taken first. -/
lemma small {X : ℕ → Ω → ℝ} (H : Std X P) (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {c L : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hA : ∀ x, |f x| ≤ 2*c) (hB : ∀ x, |deriv f x| ≤ 2*c)
    (hl : ∀ x y, |deriv f (x+y) - deriv f x| ≤ |y| * (2*c + 2*c*|x| + L)) :
    |∫ ω, (deriv f (avg X (k+1) ω) - avg X (k+1) ω * f (avg X (k+1) ω)) ∂P| ≤
      ∫ ω, (1 + X 0 ω ^ 2) * K c L (X 0 ω / √((k:ℝ)+1)) ∂P := by
  have cd := hf.continuous_deriv le_rfl
  have mV := H.measV k
  rw [← H.law (F := fun x => (1+x^2) * K c L (x/√((k:ℝ)+1)))
    (by have := K_meas c L; fun_prop) k]
  apply H.error k hf hA hB (K_meas c L)
  · intro y θ hθ
    apply min_le_min_left
    rw [abs_mul,abs_of_nonneg hθ.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg y) hθ.2) (by positivity)
  · intro y
    have b (v : ℝ) : |deriv f (v+y) - deriv f v| ≤ 4*c :=
      (abs_sub _ _).trans (by linarith [hB (v+y),hB v])
    have i : Integrable (fun ω => |deriv f (Std.V X k ω + y) - deriv f (Std.V X k ω)|) P :=
      Integrable.of_bound (by fun_prop) (4*c) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_abs]; exact b _)
    apply le_min
    · refine (integral_mono i (integrable_const (4*c)) fun ω => b _).trans (by simp)
    · have iV := ((H.lpV k).integrable (by norm_num)).abs
      have i1 : Integrable (fun ω => 2*c + 2*c*|Std.V X k ω|) P :=
        (integrable_const (2*c)).add (iV.const_mul (2*c))
      have j : Integrable (fun ω => |y| * (2*c + 2*c*|Std.V X k ω| + L)) P :=
        (i1.add (integrable_const L)).const_mul |y|
      refine (integral_mono i j fun ω => hl _ _).trans ?_
      rw [integral_const_mul,integral_add i1
        (integrable_const L),integral_add (integrable_const _) (iV.const_mul (2*c)),
        integral_const_mul (2*c) (fun ω => |Std.V X k ω|)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg y)
      simp only [integral_const,probReal_univ,one_smul]
      nlinarith [H.absV k]
  · have i := (integrable_const (μ := P) (1:ℝ)).add (H.lp k).integrable_sq
    apply i.mul_bdd (c := 4*c)
      ((K_meas c L).comp ((H.meas k).div_const _)).aestronglyMeasurable
    filter_upwards with ω
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (K_nonneg hc hL _)]
    exact min_le_left _ _

/-- Step 4: the bound tends to zero by dominated convergence. -/
lemma vanish {X : ℕ → Ω → ℝ} (H : Std X P) {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) :
    Tendsto (fun k : ℕ => ∫ ω, (1 + X 0 ω ^ 2) * K c L (X 0 ω / √((k:ℝ)+1)) ∂P) atTop (𝓝 0) := by
  have m0 := H.meas 0
  have mK := K_meas c L
  rw [← integral_zero Ω ℝ (μ := P)]
  apply tendsto_integral_of_dominated_convergence (fun ω => (1 + X 0 ω ^ 2) * (4*c))
  · intro k; exact (by fun_prop : Measurable _).aestronglyMeasurable
  · exact ((integrable_const 1).add (H.lp 0).integrable_sq).mul_const _
  · intro k
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (K_nonneg hc hL _))]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  · filter_upwards with ω
    have s : Tendsto (fun k : ℕ => √((k:ℝ)+1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have y : Tendsto (fun k : ℕ => X 0 ω / √((k:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop s
    have z : Tendsto (fun k : ℕ => K c L (X 0 ω / √((k:ℝ)+1))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => K_nonneg hc hL _) (fun _ => min_le_right _ _)
        (by simpa using y.abs.mul_const (4*c+L))
    simpa using z.const_mul (1 + X 0 ω ^ 2)

/-- prob.limits.clt.proof-by-stein. The sum almost satisfies Stein's equation. -/
theorem clt {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m s : ℝ} (hs : 0 < s) (mean : P[X 0] = m)
    (variance : (∫ ω, (X 0 ω - m)^2 ∂P) = s^2) :
    Weak.CdfConv (fun n => P.map (S X m s n)) (gaussianReal 0 1) ∧
    ∀ a b : ℝ, a < b → Tendsto (fun n => P.real {ω | a < S X m s n ω ∧ S X m s n ω ≤ b})
      atTop (𝓝 (∫ x in Ioc a b, gaussianPDFReal 0 1 x)) := by
  apply Standardise.reduce mx ind same hs mean variance
  intro Y my indY sameY _ zero _ one g hg
  have H : Std Y P := ⟨my,indY,sameY,zero,one⟩
  obtain ⟨B,hB⟩ := hg.2 0 (by decide)
  obtain ⟨L,hL⟩ := hg.2 1 (by decide)
  simp only [iteratedDeriv_zero] at hB
  simp only [iteratedDeriv_one] at hL
  have cg := hg.1.continuous
  let c := B + |∫ y, g y ∂G|
  have hc (x) : |g x - ∫ y, g y ∂G| ≤ c := (abs_sub _ _).trans (add_le_add_left (hB x) _)
  have c0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have L0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have lip (x y : ℝ) : |g x - g y| ≤ L * |x-y| := by
    simpa using Stein.lip (hg.1.of_le (by norm_num)) hL y (x-y)
  rw [← tendsto_add_atTop_iff_nat 1]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (vanish H c0 L0)
  have mS : Measurable (avg Y (k+1)) := by unfold avg; fun_prop
  obtain ⟨f,cf,hA,hD,e,hl⟩ := equation (P := P) cg hc lip mS
  rw [Real.norm_eq_abs,e]
  exact small H k cf c0 L0 hA hD hl

end Arche.Lessons.CentralLimit.CltStein

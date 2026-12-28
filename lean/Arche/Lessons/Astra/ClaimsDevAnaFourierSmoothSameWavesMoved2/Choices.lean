import Arche.Lessons.Next.CxWaves.FalseSmooth
import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Shared

open Filter Topology MeasureTheory
open scoped Real ContDiff
open Arche.Lessons.Next.CxWaves
open Arche.Lessons.Next.CxWaves.Localisation
open Arche.Lessons.FourierSeries
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Choices

namespace Corner
open Arche.Lessons.FourierPointwise.Shared

open Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Shared

lemma third {n : ℤ} (hn : n ≠ 0) :
    (∫ x in (0:ℝ)..1, (↑|x - 1/2| : ℂ) * wave (-n) x) =
      2 * (wave (-n) (1/2) - 1) / rate (-n)^2 := by
  have c : Continuous (fun x : ℝ => (↑|x - 1/2| : ℂ) * wave (-n) x) := by fun_prop
  have l : (∫ x in (0:ℝ)..1/2, (↑|x - 1/2| : ℂ) * wave (-n) x) =
      ∫ x in (0:ℝ)..1/2, (1/2 - x : ℂ) * wave (-n) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
    push_cast
    rfl
  have r : (∫ x in (1/2:ℝ)..1, (↑|x - 1/2| : ℂ) * wave (-n) x) =
      ∫ x in (1/2:ℝ)..1, ((x : ℂ) - 1/2) * wave (-n) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    push_cast
    rfl
  have dl (x : ℝ) : HasDerivAt (fun t : ℝ => (1/2 - t : ℂ)) (-1) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub (1/2 : ℂ)
  have dr (x : ℝ) : HasDerivAt (fun t : ℝ => ((t : ℂ) - 1/2)) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (1/2 : ℂ)
  have h := neg_ne_zero.mpr hn
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 (1/2))
      (c.intervalIntegrable (1/2) 1), l, r,
    parts h 0 (1/2) (v := fun _ => -1) dl continuous_const,
    parts h (1/2) 1 (v := fun _ => 1) dr continuous_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    wave_integral h, wave_integral h, endpoint, wave_at]
  push_cast
  ring

def shape (x : ℝ) : ℂ := ↑|x - 1/2|

def f (x : ℝ) := AddCircle.liftIco 1 0 shape (x : AddCircle (1:ℝ))

lemma cont : Continuous f := by
  have c := AddCircle.liftIco_zero_continuous (p := (1:ℝ)) (f := shape)
    (by norm_num [shape]) (by unfold shape; fun_prop)
  exact c.comp (by fun_prop : Continuous (fun x : ℝ => (x : AddCircle (1:ℝ))))

lemma per (x : ℝ) : f (x+1) = f x := by
  rw [f,f,AddCircle.coe_add,AddCircle.coe_period,add_zero]

lemma value (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) : f x = shape x :=
  AddCircle.liftIco_zero_coe_apply hx

lemma no : ¬ ContDiff ℝ 1 f := by
  intro h
  have d : Differentiable ℝ (fun x : ℝ => (f (x+1/2)).re) :=
    Complex.reCLM.differentiable.comp ((h.differentiable one_ne_zero).comp (by fun_prop))
  apply not_differentiableAt_abs_zero
  refine (d 0).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show -(1/2:ℝ) < 0 by norm_num) (show (0:ℝ) < 1/2 by norm_num)]
    with x hx
  rw [value _ ⟨by linarith [hx.1],by linarith [hx.2]⟩]
  simp [shape]

lemma bound (n : ℤ) (hn : n ≠ 0) : ‖Localisation.coeff f n‖ ≤ 1/(n:ℝ)^2 := by
  have eq : Localisation.coeff f n = ∫ x in (0:ℝ)..1, (↑|x - 1/2| : ℂ) * wave (-n) x := by
    unfold Localisation.coeff
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [value _ ⟨hx.1.le,hx.2⟩]
    rfl
  rw [eq,third hn,half]
  split
  · simp; positivity
  simp only [rate,norm_div,norm_mul,norm_pow,Complex.norm_intCast,Int.cast_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,Complex.norm_ofNat,
    mul_one,show (-1:ℂ)-1 = -2 by norm_num,norm_neg]
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [mul_pow,mul_pow,sq_abs]
  field_simp
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith [Real.pi_gt_three]

end Corner

def Weighted (f : ℝ → ℂ) := Summable (fun n : ℤ => |(n:ℝ)| * ‖coeff f n‖)

lemma absSum : Summable fun n : ℤ => ‖coeff Corner.f n‖ := by
  refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)) ?_
  filter_upwards [show ∀ᶠ n : ℤ in cofinite, n ≠ 0 from (Set.finite_singleton (0:ℤ)).compl_mem_cofinite] with n hn
  simpa using Corner.bound n hn

lemma cube {f : ℝ → ℂ} (h : ∀ n : ℤ, n ≠ 0 → ‖coeff f n‖ ≤ 1/|(n:ℝ)|^3) :
    Weighted f := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))
  by_cases hn : n = 0
  · simp [hn]
  have ne : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left (h n hn) (abs_nonneg _)).trans_eq ?_
  rw [pow_succ, sq_abs]
  field_simp

lemma finite {f : ℝ → ℂ} (h : ∀ n : ℤ, 100 < |n| → coeff f n = 0) : Weighted f := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-100:ℤ) 100) fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  rw [h n (by rw [lt_abs]; omega),norm_zero,mul_zero]

theorem which_bounds :
    (∀ f : ℝ → ℂ, Continuous f → (∀ x, f (x + 1) = f x) →
      ((∀ n : ℤ, n ≠ 0 → ‖coeff f n‖ ≤ 1/|(n:ℝ)|^3) → ContDiff ℝ 1 f) ∧
      (Weighted f → ContDiff ℝ 1 f) ∧
      ((∀ n : ℤ, 100 < |n| → coeff f n = 0) → ContDiff ℝ 1 f)) ∧
    (∃ f : ℝ → ℂ, Continuous f ∧ (∀ x, f (x + 1) = f x) ∧
      (∀ n : ℤ, n ≠ 0 → ‖coeff f n‖ ≤ 1/(n:ℝ)^2) ∧
      (Summable fun n : ℤ => ‖coeff f n‖) ∧ ¬ ContDiff ℝ 1 f) := by
  refine ⟨?_,⟨Corner.f,Corner.cont,Corner.per,Corner.bound,absSum,Corner.no⟩⟩
  intro f hf hp
  have good (hw : Weighted f) : ContDiff ℝ 1 f := by
    simpa using (SmoothConverse.part_a hf hp 1 (by simpa [Weighted] using hw)).1
  exact ⟨fun h => good (cube h),good,fun h => good (finite h)⟩

def Decay (f : ℝ → ℂ) := Tendsto (fun n : ℤ => (n : ℂ) * coeff f n) cofinite (𝓝 0)

lemma positive {f : ℝ → ℂ} (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x)
    (h : ContDiff ℝ 1 f) :
    Decay f ∧ TendstoUniformly (fun N => partialSum N f) f atTop := by
  let F := circle f hf hp
  have hc : Continuous (deriv f) := (contDiff_one_iff_deriv.mp h).2
  have hd : Differentiable ℝ f := h.differentiable one_ne_zero
  have gp (x : ℝ) : deriv f (x+1) = deriv f x := by
    simpa using SmoothConverse.iteratedDeriv_periodic hp 1 x
  let G := circle (deriv f) hc gp
  have d : Smooth.D F G := fun x => (hd x).hasDerivAt
  have l := Smooth.repeated (fun j => if j = 0 then F else G) 1 (by
    intro j hj
    have e : j = 0 := by omega
    subst j
    exact d)
  constructor
  · simpa only [Decay,ite_true,pow_one,F,a_circle] using l.2
  · have s : Summable (fun n => ‖coeff f n‖) := by
      simpa only [F,a_circle] using (Smooth.absolute d).1
    have u := (SmoothConverse.part_a hf hp 0 (by simpa using s)).2 0 le_rfl
    simp only [SmoothConverse.term,pow_zero,one_mul,iteratedDeriv_zero] at u
    intro V hV
    exact Finset.tendsto_Icc_neg.eventually (u V hV)

theorem which_implications :
    (∀ f : ℝ → ℂ, Continuous f → (∀ x, f (x + 1) = f x) →
      (ContDiff ℝ 1 f → Decay f ∧ TendstoUniformly (fun N => partialSum N f) f atTop) ∧
      ((∀ k : ℕ, Tendsto (fun n : ℤ => (n : ℂ)^k * coeff f n) cofinite (𝓝 0)) →
        ContDiff ℝ ∞ f)) ∧
    (∃ f : ℝ → ℂ, Continuous f ∧ (∀ x, f (x + 1) = f x) ∧ Decay f ∧ ¬ ContDiff ℝ 1 f) ∧
    (∃ f : ℝ → ℂ, Continuous f ∧ (∀ x, f (x + 1) = f x) ∧
      (Summable fun n : ℤ => ‖coeff f n‖) ∧ ¬ ContDiff ℝ 1 f) := by
  refine ⟨fun _ hf hp => ⟨positive hf hp,(SmoothConverse.part_b hf hp).mpr⟩,
    ⟨FalseSmooth.f,FalseSmooth.f_continuous,FalseSmooth.f_periodic,FalseSmooth.tendsto_coeff,?_⟩,
    ⟨Corner.f,Corner.cont,Corner.per,absSum,Corner.no⟩⟩
  intro h
  exact FalseSmooth.no_derivative ⟨_,(contDiff_one_iff_deriv.mp h).2,
    fun x => (h.differentiable one_ne_zero x).hasDerivAt⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Choices


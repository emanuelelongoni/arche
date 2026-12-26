import Arche.Lessons.FourierPointwise.Shared

open MeasureTheory Arche.Lessons.FourierPointwise.Shared
open scoped Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Sliding

def avg (h : ℝ) (f : ℝ → ℂ) (x : ℝ) := (∫ s in x..x+h, f s) / (h : ℂ)

lemma avg_eq (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    avg h f x = (∫ s in (0:ℝ)..h, f (x+s)) / (h : ℂ) := by
  rw [avg, intervalIntegral.integral_comp_add_left f, add_zero]

lemma avg_per {f : ℝ → ℂ} (hp : Function.Periodic f 1) (h : ℝ) :
    Function.Periodic (avg h f) 1 := by
  intro x
  rw [avg_eq, avg_eq]
  simp_rw [show ∀ s : ℝ, x + 1 + s = x + s + 1 by intro s; ring, hp _]

lemma avg_deriv {f : ℝ → ℂ} (hf : Continuous f) (h x : ℝ) :
    HasDerivAt (avg h f) ((f (x+h) - f x) / h) x := by
  let F (t : ℝ) := ∫ s in (0:ℝ)..t, f s
  have d (t : ℝ) : HasDerivAt F (f t) t := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have e : avg h f = fun y => (F (y+h) - F y) / (h : ℂ) := by
    funext y
    rw [avg, show F (y+h) - F y = _ from intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable 0 (y+h)) (hf.intervalIntegrable 0 y)]
  rw [e]
  have dh : HasDerivAt (fun y => F (y+h)) (f (x+h)) x := by
    simpa using! (d (x+h)).scomp x ((hasDerivAt_id' x).add_const h)
  exact (dh.sub (d x)).div_const _

lemma smooth {f : ℝ → ℂ} (hf : Continuous f) (h : ℝ) : ContDiff ℝ 1 (avg h f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (avg_deriv hf h x).differentiableAt, ?_⟩
  rw [show deriv (avg h f) = fun x => (f (x+h) - f x) / (h : ℂ) from
    funext fun x => (avg_deriv hf h x).deriv]
  fun_prop

lemma shift {f : ℝ → ℂ} (hp : Function.Periodic f 1) (a : ℝ) (n : ℤ) :
    coeff (fun x => f (x+a)) n = wave n a * coeff f n := by
  let g (x : ℝ) := f x * wave (-n) x
  have pg : Function.Periodic g 1 := fun x => by simp only [g, hp x, wave_per (-n) x]
  have eg : (∫ x in (0 : ℝ)..1, g (x+a)) = coeff f n := by
    rw [intervalIntegral.integral_comp_add_right g, zero_add, add_comm 1 a,
      pg.intervalIntegral_add_eq a 0, zero_add]
    rfl
  have e : (fun x => f (x+a) * wave (-n) x) = fun x => wave n a * g (x+a) := by
    funext x
    unfold g
    rw [show wave (-n) x = wave (-n) (x+a) * wave n a by
      simpa using wave_sub (-n) (x+a) a]
    ring
  change (∫ x in (0 : ℝ)..1, f (x+a) * wave (-n) x) = _
  rw [e, intervalIntegral.integral_const_mul, eg]

private lemma swap {h : ℝ} (hh : 0 < h) (F : ℝ → ℝ → ℂ)
    (hc : Continuous (Function.uncurry F)) :
    (∫ x in (0:ℝ)..1, ∫ s in (0:ℝ)..h, F x s) =
      ∫ s in (0:ℝ)..h, ∫ x in (0:ℝ)..1, F x s := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hh.le]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

lemma multiplier {h : ℝ} (hh : 0 < h) {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f 1) (n : ℤ) :
    coeff (avg h f) n = ((∫ s in (0:ℝ)..h, wave n s) / (h : ℂ)) * coeff f n := by
  let F := fun (x s : ℝ) => f (x+s) * wave (-n) x
  have c : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have e (x : ℝ) : avg h f x * wave (-n) x = (∫ s in (0:ℝ)..h, F x s) / (h : ℂ) := by
    unfold F
    rw [avg_eq, intervalIntegral.integral_mul_const]
    ring
  have s (t : ℝ) : (∫ x in (0:ℝ)..1, F x t) = wave n t * coeff f n := shift hp t n
  unfold coeff at *
  simp_rw [e, intervalIntegral.integral_div, swap hh F c, s, intervalIntegral.integral_mul_const]
  ring

lemma coefficients {h : ℝ} (hh : 0 < h) {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f 1) :
    coeff (avg h f) 0 = coeff f 0 ∧
    ∀ n : ℤ, n ≠ 0 → coeff (avg h f) n =
      (wave n h - 1) / (2 * π * Complex.I * n * h) * coeff f n := by
  constructor
  · rw [multiplier hh hf hp]
    simp [hh.ne']
  · intro n hn
    have ne : (2 * π * Complex.I * n : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, hn]
    rw [multiplier hh hf hp, show (∫ s in (0:ℝ)..h, wave n s) =
      (wave n h - wave n 0) / (2 * π * Complex.I * n) from integral_exp_mul_complex ne, wave_at]
    ring

def domain := {f : ℝ → ℂ | Continuous f ∧ Function.Periodic f 1}

private lemma constant_of_periods {h : ℝ} (hi : Irrational h)
    {f : ℝ → ℂ} (cf : Continuous f) (p : Function.Periodic f 1)
    (q : Function.Periodic f h) : ∀ x, f x = f 0 := by
  let D : AddSubgroup ℝ := {
    carrier := {t | Function.Periodic f t}
    zero_mem' := Function.periodic_with_period_zero f
    add_mem' := fun a b => Function.Periodic.add_period a b
    neg_mem' := fun a => Function.Periodic.neg a }
  have le : AddSubgroup.closure ({h, 1} : Set ℝ) ≤ D := by
    rw [AddSubgroup.closure_le, Set.pair_subset_iff]
    exact ⟨q, p⟩
  have dense : Dense (D : Set ℝ) :=
    (dense_addSubgroupClosure_pair_iff.mpr (by simpa using hi : Irrational (h / 1))).mono le
  have e : (D : Set ℝ) ⊆ {t | f t = f 0} :=
    fun t ht => Function.Periodic.eq (show Function.Periodic f t from ht)
  exact fun x => closure_minimal e (isClosed_eq cf continuous_const) (dense x)

lemma injective {h : ℝ} (hh : 0 < h) (hi : Irrational h) : Set.InjOn (avg h) domain := by
  rintro f ⟨cf,pf⟩ g ⟨cg,pg⟩ he
  let d := fun x => f x - g x
  have cd : Continuous d := cf.sub cg
  have pd : Function.Periodic d 1 := fun x => by simp only [d, pf x, pg x]
  have zero : avg h d = 0 := by
    funext x
    change (∫ s in x..x+h, f s - g s) / (h : ℂ) = 0
    rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
      sub_div]
    exact sub_eq_zero.mpr (congrFun he x)
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have q : Function.Periodic d h := by
    intro x
    have e := (avg_deriv cd h x).deriv
    rw [zero, deriv_zero, Pi.zero_apply] at e
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right hn)
  have con := constant_of_periods hi cd pd q
  have atZero := congrFun zero 0
  change (∫ s in (0:ℝ)..0+h, d s) / (h : ℂ) = 0 at atZero
  rw [zero_add, show d = fun _ => d 0 from funext con, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul, mul_div_cancel_left₀ _ hn] at atZero
  exact funext fun x => sub_eq_zero.mp ((con x).trans atZero)

lemma counter {h : ℝ} (hr : ¬ Irrational h) :
    ∃ n : ℤ, n ≠ 0 ∧ wave n ∈ domain ∧ wave n ≠ 0 ∧ avg h (wave n) = 0 := by
  rw [irrational_iff_ne_rational] at hr
  push Not at hr
  obtain ⟨p,q,hq,e⟩ := hr
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have eq : wave q h = 1 := by
    rw [wave, e]
    push_cast
    rw [show 2 * (π : ℂ) * Complex.I * q * ((p:ℂ)/q) =
      p * (2 * π * Complex.I) by field_simp, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨q, hq, ⟨wave_cont _, wave_per _⟩, ?_, ?_⟩
  · intro z
    have := congrFun z 0
    simp at this
  · funext x
    have step : wave q (x+h) = wave q x := by
      simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add]
      exact (congrArg (fun z => wave q x * z) eq).trans (mul_one (wave q x))
    have ne : (2 * π * Complex.I * q : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, hq]
    rw [avg, show (∫ s in x..x+h, wave q s) =
      (wave q (x+h) - wave q x) / (2 * π * Complex.I * q) from integral_exp_mul_complex ne,
      step, sub_self, zero_div, zero_div, Pi.zero_apply]

theorem sliding {h : ℝ} (hh : 0 < h) (_hu : h < 1) :
    (∀ f ∈ domain, ContDiff ℝ 1 (avg h f) ∧ Function.Periodic (avg h f) 1 ∧
      (∀ x, HasDerivAt (avg h f) ((f (x+h) - f x) / h) x) ∧
      coeff (avg h f) 0 = coeff f 0 ∧
      ∀ n : ℤ, n ≠ 0 → coeff (avg h f) n =
        (wave n h - 1) / (2 * π * Complex.I * n * h) * coeff f n) ∧
    (Set.InjOn (avg h) domain ↔ Irrational h) := by
  refine ⟨fun f hf => ⟨smooth hf.1 h, avg_per hf.2 h, avg_deriv hf.1 h,
    coefficients hh hf.1 hf.2⟩, ?_, injective hh⟩
  intro inj
  by_contra hr
  obtain ⟨n, _, mem, ne, e⟩ := counter hr
  have z : (0 : ℝ → ℂ) ∈ domain := ⟨continuous_const, fun _ => rfl⟩
  have ez : avg h 0 = 0 := by funext x; simp [avg]
  exact ne (inj mem z (e.trans ez.symm))

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Sliding

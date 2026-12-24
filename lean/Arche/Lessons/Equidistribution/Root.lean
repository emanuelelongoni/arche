import Mathlib
import Arche.Lessons.FourierSeries.Differences
open Filter Topology MeasureTheory Set intervalIntegral
open scoped Real
noncomputable section
namespace Arche.Lessons.Equidistribution.Root
open Arche.Lessons.FourierSeries.Weyl (A avg)
open Arche.Lessons.FourierSeries.Differences (wave form test unit)

/-- The wave `e^{2πihs}` for real `s`. -/
def E (h : ℤ) (s : ℝ) : ℂ := Complex.exp (2*π*Complex.I*h*s)
/-- The function `u(t) = e^{2πih√t}`. -/
def u (h : ℤ) (t : ℝ) : ℂ := E h (√t)

variable {h : ℤ}

lemma normE (s : ℝ) : ‖E h s‖ = 1 := by
  rw [E, show 2*π*Complex.I*h*s = ((2*π*h*s : ℝ):ℂ)*Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma contE : Continuous (E h) := by unfold E; fun_prop
lemma contu : Continuous (u h) := contE.comp Real.continuous_sqrt

lemma derivE (s : ℝ) : HasDerivAt (E h) (2*π*Complex.I*h * E h s) s := by
  have a : HasDerivAt (fun s : ℝ => 2*π*Complex.I*h*(s:ℂ)) (2*π*Complex.I*h) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2*π*Complex.I*h)
  have b := a.cexp
  rw [mul_comm (Complex.exp _)] at b
  exact b

/-- The derivative of `u`. -/
def du (h : ℤ) (t : ℝ) : ℂ := (1/(2*√t)) • (2*π*Complex.I*h * E h (√t))

lemma derivu {t : ℝ} (ht : 0 < t) : HasDerivAt (u h) (du h t) t :=
  (derivE (√t)).scomp t (Real.hasDerivAt_sqrt ht.ne')

/-- `|u'(t)| = π|h|/√t`. -/
lemma normdu (t : ℝ) : ‖du h t‖ = π*|(h:ℝ)|/√t := by
  rw [du, norm_smul, norm_mul, normE, Real.norm_of_nonneg (by positivity)]
  simp [abs_of_pos Real.pi_pos]
  ring

lemma derivBound {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => 2*π*|(h:ℝ)| * √t) (π*|(h:ℝ)|/√t) t := by
  convert (Real.hasDerivAt_sqrt ht.ne').const_mul (2*π*|(h:ℝ)|) using 1
  field_simp

lemma intBound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => π*|(h:ℝ)|/√t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact integrableOn_deriv_of_nonneg (g := fun t => 2*π*|(h:ℝ)| * √t)
    (by fun_prop) (fun t ht => derivBound (ha.trans_lt ht.1)) (fun t _ => by positivity)

lemma valBound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, π*|(h:ℝ)|/√t = 2*π*|(h:ℝ)| * √b - 2*π*|(h:ℝ)| * √a :=
  integral_eq_sub_of_hasDerivAt_of_le hab (f := fun t => 2*π*|(h:ℝ)| * √t)
    (by fun_prop) (fun t ht => derivBound (ha.trans_lt ht.1)) (intBound ha hab)

/-- `|u(b)-u(a)|` is at most the integral of `|u'|`. -/
lemma change {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖u h b - u h a‖ ≤ ∫ t in a..b, π*|(h:ℝ)|/√t := by
  have i : IntervalIntegrable (du h) volume a b := by
    apply (intBound (h := h) ha hab).mono_fun
    · apply Measurable.aestronglyMeasurable
      unfold du E
      fun_prop
    · filter_upwards with t
      rw [normdu, Real.norm_of_nonneg (by positivity)]
  rw [← integral_eq_sub_of_hasDerivAt_of_le hab contu.continuousOn
    (fun t ht => derivu (ha.trans_lt ht.1)) i]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
  simp only [normdu]

/-- x.nt.equidistribution.root.solution, step 1: the sum is close to the integral. -/
theorem sumIntegral (h : ℤ) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, u h ((k:ℝ)+1) - ∫ t in (0:ℝ)..N, u h t‖ ≤ 2*π*|(h:ℝ)| * √N := by
  have ii (a b : ℝ) : IntervalIntegrable (u h) volume a b := contu.intervalIntegrable a b
  have cell (k : ℕ) : ‖u h ((k:ℝ)+1) - ∫ t in (k:ℝ)..((k+1:ℕ):ℝ), u h t‖ ≤
      ∫ t in (k:ℝ)..((k+1:ℕ):ℝ), π*|(h:ℝ)|/√t := by
    have k0 : (0:ℝ) ≤ k := by positivity
    have e : u h ((k:ℝ)+1) - ∫ t in (k:ℝ)..((k+1:ℕ):ℝ), u h t =
        ∫ t in (k:ℝ)..((k+1:ℕ):ℝ), (u h ((k:ℝ)+1) - u h t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (ii _ _),
        intervalIntegral.integral_const]
      simp
    rw [e]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k:ℝ)) (b := ((k+1:ℕ):ℝ))
      (f := fun t => u h ((k:ℝ)+1) - u h t) (C := ∫ t in (k:ℝ)..((k+1:ℕ):ℝ), π*|(h:ℝ)|/√t) (by
        intro t ht
        push_cast at ht ⊢
        rw [uIoc_of_le (by linarith)] at ht
        refine (change (k0.trans ht.1.le) ht.2).trans ?_
        apply integral_mono_interval ht.1.le ht.2 le_rfl
        · filter_upwards with s using by simp only [Pi.zero_apply]; positivity
        · exact intBound k0 (by linarith))
    simpa using b
  have s1 : ∫ t in (0:ℝ)..N, u h t = ∑ k ∈ Finset.range N, ∫ t in (k:ℝ)..((k+1:ℕ):ℝ), u h t := by
    simpa using (sum_integral_adjacent_intervals (a := fun k : ℕ => (k:ℝ)) (n := N)
      (fun k _ => ii _ _)).symm
  have s2 : ∑ k ∈ Finset.range N, ∫ t in (k:ℝ)..((k+1:ℕ):ℝ), π*|(h:ℝ)|/√t =
      ∫ t in (0:ℝ)..N, π*|(h:ℝ)|/√t := by
    simpa using sum_integral_adjacent_intervals (a := fun k : ℕ => (k:ℝ)) (n := N)
      (f := fun t => π*|(h:ℝ)|/√t) (μ := volume)
      (fun k _ => intBound (by positivity) (by push_cast; linarith))
  rw [s1, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => cell k).trans ?_)
  rw [s2, valBound le_rfl (by positivity)]
  simp

/-- x.nt.equidistribution.root.solution, step 2: substitute `t = s²` and integrate by parts. -/
theorem integralBound (hh : h ≠ 0) (N : ℕ) :
    ‖∫ t in (0:ℝ)..N, u h t‖ ≤ 2*√N/(π*|(h:ℝ)|) := by
  let c : ℂ := 2*π*Complex.I*h
  have hc : c ≠ 0 := by simp [c, hh, Real.pi_ne_zero]
  have nc : ‖c‖ = 2*π*|(h:ℝ)| := by simp [c, abs_of_pos Real.pi_pos]
  have r0 : 0 ≤ √(N:ℝ) := Real.sqrt_nonneg _
  have sub : ∫ t in (0:ℝ)..N, u h t = ∫ s in (0:ℝ)..√N, (2*s) • E h s := by
    have := integral_deriv_smul_comp (a := 0) (b := √(N:ℝ)) (f := fun s => s^2)
      (f' := fun s => 2*s) (g := u h) (fun s _ => by simpa using hasDerivAt_pow 2 s)
      (by fun_prop) contu
    rw [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
    rw [← this]
    apply integral_congr
    intro s hs
    rw [uIcc_of_le r0] at hs
    simp [u, Real.sqrt_sq hs.1]
  let G (s : ℝ) : ℂ := (2*s) • (E h s / c)
  have dG (s : ℝ) : HasDerivAt G ((2*s) • E h s + (2:ℝ) • (E h s / c)) s := by
    have a : HasDerivAt (fun s : ℝ => 2*s) 2 s := by simpa using (hasDerivAt_id s).const_mul (2:ℝ)
    have b := (derivE (h := h) s).div_const c
    rw [show 2*π*Complex.I*h*E h s/c = E h s by change c*E h s/c = _; field_simp] at b
    exact a.smul b
  have c1 : Continuous fun s : ℝ => (2*s) • E h s := by have := contE (h := h); fun_prop
  have c2 : Continuous fun s : ℝ => (2:ℝ) • (E h s / c) := by have := contE (h := h); fun_prop
  have parts := integral_eq_sub_of_hasDerivAt (a := 0) (b := √(N:ℝ)) (fun s _ => dG s)
    ((c1.add c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    show G 0 = 0 by simp [G], sub_zero] at parts
  rw [sub, eq_sub_of_add_eq parts]
  have p : 0 < 2*π*|(h:ℝ)| := nc ▸ norm_pos_iff.mpr hc
  have b1 : ‖G √N‖ ≤ √N/(π*|(h:ℝ)|) := by
    simp only [G, norm_smul, norm_div, normE, nc]
    rw [Real.norm_of_nonneg (by positivity)]
    apply le_of_eq
    have : π*|(h:ℝ)| ≠ 0 := by intro e; rw [mul_assoc, e] at p; simp at p
    field_simp
  have b2 : ‖∫ s in (0:ℝ)..√N, (2:ℝ) • (E h s / c)‖ ≤ √N/(π*|(h:ℝ)|) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1/(π*|(h:ℝ)|)) ?_).trans ?_
    · intro s _
      rw [norm_smul, norm_div, normE, nc, Real.norm_of_nonneg (by positivity)]
      apply le_of_eq
      have : π*|(h:ℝ)| ≠ 0 := by intro e; rw [mul_assoc, e] at p; simp at p
      field_simp
    · rw [sub_zero, abs_of_nonneg r0]
      exact le_of_eq (by ring)
  refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq (by ring)))

/-- x.nt.equidistribution.root.solution. The sequence `√1, √2, √3, …` is equidistributed modulo
one; index `k` stands for `k+1`. -/
theorem root : A (fun k : ℕ => √((k:ℝ)+1)) := by
  apply (test _).mpr
  intro h hh
  have e : (fun k : ℕ => wave h (√((k:ℝ)+1))) = fun k : ℕ => u h ((k:ℝ)+1) := by
    funext k
    rw [form, u, E]
    rfl
  change Tendsto (avg (fun k : ℕ => wave h (√((k:ℝ)+1)))) atTop (𝓝 0)
  rw [e]
  let C := 2*π*|(h:ℝ)| + 2/(π*|(h:ℝ)|)
  have lim : Tendsto (fun N : ℕ => C/√N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero_norm' _ lim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [avg, norm_div, Complex.norm_natCast, div_le_iff₀ hN']
  have t := norm_le_norm_sub_add (∑ k ∈ Finset.range N, u h ((k:ℝ)+1)) (∫ t in (0:ℝ)..N, u h t)
  have a := sumIntegral h N
  have b := integralBound hh N
  have s : √(N:ℝ)*√N = N := Real.mul_self_sqrt hN'.le
  have sp : 0 < √(N:ℝ) := Real.sqrt_pos.mpr hN'
  calc _ ≤ 2*π*|(h:ℝ)| * √N + 2*√N/(π*|(h:ℝ)|) := t.trans (add_le_add a b)
    _ = C*√N := by unfold C; ring
    _ = C/√N*(√N*√N) := by field_simp
    _ = _ := by rw [s]

end Arche.Lessons.Equidistribution.Root

import Mathlib
open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.Cotangent

open intervalIntegral
open scoped FourierTransform
noncomputable def wave (x t : ℝ) : ℂ := ↑(cos (π*x*(2*t-1)))
noncomputable def periodicWave (x : ℝ) : C(AddCircle (1:ℝ), ℂ) :=
  ⟨AddCircle.liftIco 1 0 (wave x), AddCircle.liftIco_zero_continuous
    (by norm_num [wave]) (by unfold wave; fun_prop)⟩

noncomputable def mode (x : ℝ) (n : ℤ) (t : ℝ) :=
  AddCircle.fourier (-n) (t : AddCircle (1:ℝ)) * wave x t

lemma mirrorMode (x t : ℝ) (n : ℤ) :
    mode x n t + mode x n (1-t) =
    ↑(2*cos (2*π*n*t)*cos (π*x*(2*t-1))) := by
  have e : ((1-t:ℝ) : AddCircle (1:ℝ)) = -(t : AddCircle (1:ℝ)) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
  unfold mode wave
  rw [e, show 2*(1-t)-1 = -(2*t-1) by ring, mul_neg, cos_neg, ← add_mul,
    AddCircle.fourier_coe_apply, ← AddCircle.coe_neg, AddCircle.fourier_coe_apply]
  push_cast
  rw [show 2*(π:ℂ)*Complex.I*(-n)*t/1 = -(↑(2*π*n*t : ℝ)*Complex.I) by push_cast; ring,
    show 2*(π:ℂ)*Complex.I*(-n)*(-t)/1 = ↑(2*π*n*t : ℝ)*Complex.I by push_cast; ring]
  simp only [Complex.cos]
  push_cast
  ring

set_option maxHeartbeats 500000 in
lemma coeffReal (x : ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (periodicWave x) n =
    ↑(∫ t in (0:ℝ)..1, cos (2*π*n*t)*cos (π*x*(2*t-1))) := by
  change AddCircle.fourierCoeff (AddCircle.liftIco 1 0 (wave x)) n = _
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add, div_one, one_smul, smul_eq_mul]
  have r : (∫ t in (0:ℝ)..1, AddCircle.fourier (-n) (t : AddCircle (1:ℝ)) *
      AddCircle.liftIco 1 0 (wave x) t) = ∫ t in (0:ℝ)..1, mode x n t := by
    rw [integral_of_le zero_le_one, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [AddCircle.liftIco_coe_apply (by simpa using Ioo_subset_Ico_self ht)]
    rfl
  rw [r]
  have h : Continuous (mode x n) := by unfold mode wave; fun_prop
  have m := integral_comp_sub_left (a := (0:ℝ)) (b := 1) (mode x n) 1
  rw [sub_self, sub_zero] at m
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [two_mul]
  conv_lhs => rhs; rw [← m]
  rw [← intervalIntegral.integral_add (h.intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => mode x n (1-t)) by fun_prop).intervalIntegrable _ _)]
  simp_rw [mirrorMode, fun t : ℝ => mul_assoc (2:ℝ) (cos (2*π*n*t)) (cos (π*x*(2*t-1))), intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]

lemma cosineIntegral {y : ℝ} (hy : y ≠ 0) :
    (∫ u in (0:ℝ)..1, cos (y*u)) = sin y/y := by
  rw [integral_comp_mul_left cos hy, integral_cos, mul_one, mul_zero, sin_zero,
    sub_zero, smul_eq_mul, div_eq_inv_mul]


lemma center (x : ℝ) (n : ℤ) :
    (∫ t in (0:ℝ)..1, cos (2*π*n*t)*cos (π*x*(2*t-1))) =
      (-1:ℝ)^n * ∫ u in (0:ℝ)..1, cos (π*n*u)*cos (π*x*u) := by
  let g := fun u : ℝ => cos (π*n*u)*cos (π*x*u)
  have hc : Continuous g := by unfold g; fun_prop
  have sym : (∫ t in (-1:ℝ)..0, g t) = ∫ t in (0:ℝ)..1, g t := by
    simpa [g] using (integral_comp_neg (a := (0:ℝ)) (b := 1) g).symm
  have e : ∀ t : ℝ, cos (2*π*n*t)*cos (π*x*(2*t-1)) = (-1:ℝ)^n * g (2*t-1) := by
    intro t
    unfold g
    rw [show 2*π*n*t = π*n*(2*t-1)+n*π by ring, cos_add_int_mul_pi, mul_assoc]
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_comp_mul_sub g two_ne_zero,
    mul_zero, zero_sub, mul_one, show (2:ℝ)-1 = 1 by norm_num,
    ← integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
      (hc.intervalIntegrable 0 1), sym, smul_eq_mul, ← two_mul,
    inv_mul_cancel_left₀ two_ne_zero]

def good (x : ℝ) := ∀ n : ℤ, x ≠ n

lemma plus {x : ℝ} (h : good x) (n : ℤ) : x+(n:ℝ) ≠ 0 := by
  simpa [← sub_eq_add_neg, sub_ne_zero] using sub_ne_zero.mpr (h (-n))

lemma coeff {x : ℝ} (h : good x) (n : ℤ) :
    AddCircle.fourierCoeff (periodicWave x) n = ↑(sin (π*x)/π * (x/(x^2-n^2))) := by
  rw [coeffReal, center]
  congr 1
  have a := plus h n
  have b := sub_ne_zero.mpr (h n)
  have e : ∀ u : ℝ, cos (π*n*u)*cos (π*x*u) =
      (1/2:ℝ)*(cos ((π*x+n*π)*u) + cos ((π*x-n*π)*u)) := by
    intro u
    rw [cos_add_cos, show ((π*x+n*π)*u+(π*x-n*π)*u)/2 = π*x*u by ring,
      show ((π*x+n*π)*u-(π*x-n*π)*u)/2 = π*n*u by ring]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    cosineIntegral (by rw [mul_comm _ π, ← mul_add]; exact mul_ne_zero pi_ne_zero a),
    cosineIntegral (by rw [mul_comm _ π, ← mul_sub]; exact mul_ne_zero pi_ne_zero b),
    sin_add_int_mul_pi, sin_sub_int_mul_pi, mul_comm (n:ℝ) π, ← mul_add, ← mul_sub,
    sq_sub_sq]
  have z : ((-1:ℝ)^n)^2 = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  field_simp
  linear_combination 2*x*sin (π*x)*z

noncomputable def term (x : ℝ) (j : ℕ) := 2*x/(x^2-(j+1)^2)
noncomputable def frac (x : ℝ) (j : ℕ) := 1/(x-(j+1)) + 1/(x+(j+1))
lemma frac_eq {x : ℝ} (h : good x) (j : ℕ) : frac x j = term x j := by
  have a : x-((j:ℝ)+1) ≠ 0 := sub_ne_zero.mpr (by simpa using h (j+1))
  have b : x+((j:ℝ)+1) ≠ 0 := by simpa using plus h (j+1)
  unfold frac term
  rw [sq_sub_sq]
  field_simp
  ring

lemma summ {x : ℝ} (h : good x) : Summable (term x) := by
  have hz : (x:ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    exact h n (by exact_mod_cast hn.symm)
  apply Complex.summable_ofReal.mp
  apply (summable_cotTerm hz).congr
  intro j
  rw [← frac_eq h]
  unfold frac cotTerm
  push_cast
  rfl

lemma sin_ne {x : ℝ} (h : good x) : sin (π*x) ≠ 0 := by
  rw [Ne, sin_eq_zero_iff]
  rintro ⟨n, hn⟩
  rw [mul_comm π] at hn
  exact h n (mul_right_cancel₀ pi_ne_zero hn.symm)

lemma corner {x : ℝ} (h : good x) : HasSum (term x) (π*cot (π*x)-1/x) := by
  let c := sin (π*x)/π
  let a := fun n : ℤ => c*(x/(x^2-n^2))
  have sn : Summable (fun n : ℕ => a n) := by
    rw [← summable_nat_add_iff 1]
    apply ((summ h).mul_left (c/2)).congr
    intro n
    unfold term a
    push_cast
    ring
  have sa : Summable a := Summable.of_nat_of_neg sn (by simpa [a] using sn)
  have he : AddCircle.fourierCoeff (periodicWave x) = fun n => (a n : ℂ) :=
    funext (coeff h)
  have sm : Summable (AddCircle.fourierCoeff (periodicWave x)) :=
    he.symm ▸ Complex.summable_ofReal.mpr sa
  have ev := AddCircle.hasSum_fourier_series_apply_of_summable (f := periodicWave x) sm 0
  have val : periodicWave x 0 = (cos (π*x) : ℂ) := by
    change AddCircle.liftIco 1 0 (wave x) ((0:ℝ) : AddCircle (1:ℝ)) = _
    rw [AddCircle.liftIco_coe_apply (by simp)]
    simp [wave]
  simp only [AddCircle.fourier_eval_zero, smul_eq_mul, mul_one, val, he] at ev
  have hs := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_ofReal.mp ev).nat_add_neg
  have z : a 0 = c/x := by
    have q : x ≠ 0 := by simpa using h 0
    simp only [a, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
    field_simp
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, z] at hs
  have k := div_ne_zero (sin_ne h) pi_ne_zero
  convert hs.mul_left c⁻¹ using 1
  · ext n
    unfold a term
    push_cast
    rw [neg_sq]
    have : c ≠ 0 := k
    field_simp
    ring
  · unfold c
    rw [cot_eq_cos_div_sin]
    have := sin_ne h
    have q : x ≠ 0 := by simpa using h 0
    field_simp
    ring

noncomputable def partSum (x : ℝ) (N : ℕ) := 1/x + ∑ j ∈ Finset.range N, frac x j
noncomputable def symmetric (x : ℝ) (N : ℕ) :=
  ∑ j ∈ Finset.Icc (-(N:ℤ)) N, 1/(x+j)

lemma paired (x : ℝ) (N : ℕ) : symmetric x N = partSum x N := by
  induction N with
  | zero => simp [symmetric, partSum]
  | succ N ih =>
    unfold symmetric at *
    unfold partSum at *
    have e : Finset.Icc (-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) =
        insert (-((N+1:ℕ):ℤ)) (insert ((N+1:ℕ):ℤ) (Finset.Icc (-(N:ℤ)) N)) := by
      ext; simp; omega
    rw [e, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      ih, Finset.sum_range_succ]
    unfold frac
    push_cast
    simp only [← sub_eq_add_neg]
    ring

def conclusion (x : ℝ) :=
  HasSum (term x) (π*cot (π*x)-1/x) ∧ Tendsto (symmetric x) atTop (𝓝 (π*cot (π*x)))

lemma finish {x : ℝ} (h : good x) (s : HasSum (term x) (π*cot (π*x)-1/x)) :
    conclusion x := by
  refine ⟨s, ?_⟩
  have t := s.tendsto_sum_nat.const_add (1/x)
  rw [add_sub_cancel] at t
  exact t.congr fun n => by simp only [paired, partSum, frac_eq h]

/-- ana.gamma.cotangent.proof-by-fourier-series -/
theorem fourier {x : ℝ} (h : good x) : conclusion x := finish h (corner h)


noncomputable def G (x : ℝ) := 1/x + ∑' j, frac x j
noncomputable def H (x : ℝ) := π*cot (π*x) - G x

lemma localPair {x : ℝ} (n : ℕ) (p : |x| < n+1) : frac x n = term x n := by
  obtain ⟨l,r⟩ := abs_lt.mp p
  have a : x-((n:ℝ)+1) ≠ 0 := by linarith
  have b : x+((n:ℝ)+1) ≠ 0 := by linarith
  unfold frac term
  rw [sq_sub_sq]
  field_simp
  ring

lemma limG (x : ℝ) : Tendsto (partSum x) atTop (𝓝 (G x)) := by
  have sm : Summable (frac x) := by
    apply Summable.of_norm_bounded_eventually_nat
      (((summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left (4*|x|))
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (2*|x|))] with n hn
    change 2*|x| < (n:ℝ) at hn
    have d : 0 < (n:ℝ) := by linarith [abs_nonneg x]
    have p : |x| < (n:ℝ)+1 := by linarith
    have k : 4*x^2 < (n:ℝ)^2 := by nlinarith [sq_abs x, abs_nonneg x]
    have m : x^2 < ((n:ℝ)+1)^2 := by nlinarith
    rw [localPair n p, term, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos zero_lt_two, abs_of_neg (sub_neg.mpr m), neg_sub]
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (sub_pos.mpr m) (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg x) (show 0 ≤ 2*((n:ℝ)+1)^2-2*x^2-n^2 by nlinarith)]
  exact sm.hasSum.tendsto_sum_nat.const_add _

lemma shiftSum (x : ℝ) (n : ℕ) :
    partSum (x+1) n = partSum x n + 1/(x+n+1) - 1/(x-n) := by
  induction n with
  | zero => simp [partSum]
  | succ n ih =>
    unfold partSum at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
    unfold frac
    push_cast
    ring_nf

lemma halfSum (x : ℝ) (n : ℕ) :
    partSum (x/2) n + partSum ((x+1)/2) n = 2*partSum x (2*n) + 2/(x+2*n+1) := by
  induction n with
  | zero => simp [partSum]; ring
  | succ n ih =>
    unfold partSum at *
    rw [Finset.sum_range_succ _ n, Finset.sum_range_succ _ n, Nat.mul_succ,
      Finset.sum_range_succ _ (2*n+1), Finset.sum_range_succ _ (2*n)]
    unfold frac at *
    push_cast
    rw [show x/2-(n+1)=(x-(2*n+2))/2 by ring, show x/2+(n+1)=(x+(2*n+2))/2 by ring,
      show (x+1)/2-(n+1)=(x-(2*n+1))/2 by ring,
      show (x+1)/2+(n+1)=(x+(2*n+3))/2 by ring]
    simp only [div_div_eq_mul_div] at ih ⊢
    linear_combination ih

lemma periodicG : Function.Periodic G 1 := by
  intro x
  have a : Tendsto (fun n : ℕ => x+n+1) atTop atTop := by
    simp_rw [add_comm x, add_assoc]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => x-n) atTop atBot := by
    simp_rw [sub_eq_neg_add]
    exact tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have e := ((limG x).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop a)).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atBot b)
  rw [add_zero, sub_zero] at e
  exact tendsto_nhds_unique (limG _) (e.congr fun n => (shiftSum x n).symm)

lemma halveG (x : ℝ) : G (x/2) + G ((x+1)/2) = 2*G x := by
  have d : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by simp; omega) tendsto_id
  have a : Tendsto (fun n : ℕ => x+2*(n:ℝ)+1) atTop atTop := by
    simp_rw [add_comm x, add_assoc]
    apply tendsto_atTop_add_const_right
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp d
  have t := (((limG x).comp d).const_mul 2).add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop a)
  rw [add_zero] at t
  exact tendsto_nhds_unique ((limG _).add (limG _)) (t.congr fun n => (halfSum x n).symm)


lemma periodicH : Function.Periodic H 1 := by
  intro x
  unfold H
  rw [periodicG x, mul_add, mul_one, cot_eq_cos_div_sin, cot_eq_cos_div_sin,
    sin_add_pi, cos_add_pi, neg_div_neg_eq]

lemma oddH (x : ℝ) : H (-x) = -H x := by
  have e : ∀ j, frac (-x) j = -frac x j := by
    intro j
    unfold frac
    rw [show -x-((j:ℝ)+1) = -(x+(j+1)) by ring,
      show -x+((j:ℝ)+1) = -(x-(j+1)) by ring, div_neg, div_neg]
    ring
  unfold H G
  simp_rw [e, tsum_neg, mul_neg, cot_eq_cos_div_sin, cos_neg, sin_neg, div_neg]
  ring

lemma halveH (x : ℝ) : H (x/2) + H ((x+1)/2) = 2*H x := by
  let t := π*(x/2)
  have e : cot t + cot (t+π/2) = 2*cot (2*t) := by
    simp only [cot_eq_cos_div_sin, cos_add_pi_div_two, sin_add_pi_div_two,
      sin_two_mul, cos_two_mul']
    by_cases h : sin t = 0
    · simp [h]
    by_cases k : cos t = 0
    · simp [k]
    field_simp
    ring
  unfold H
  rw [sub_add_sub_comm, halveG, ← mul_add, show π*((x+1)/2) = t+π/2 by unfold t; ring,
    e, show 2*t = π*x by unfold t; ring]
  ring

noncomputable def R (u : ℝ) := (u*cos u - sin u)/u^2

lemma regular : Continuous R := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h : t = 0
  · subst t
    rw [continuousAt_iff_punctured_nhds]
    have d : ∀ u : ℝ, HasDerivAt (fun v => v*cos v - sin v) (-u*sin u) u := by
      intro u
      convert ((hasDerivAt_id' u).mul (hasDerivAt_cos u)).sub (hasDerivAt_sin u) using 1
      ring
    have q : ∀ u : ℝ, HasDerivAt (fun v => v^2) (2*u) u := by
      intro u
      simpa using! (hasDerivAt_id' u).pow 2
    have l : Tendsto (fun u : ℝ => -u*sin u/(2*u)) (𝓝[≠] 0) (𝓝 0) := by
      have c : Continuous (fun u : ℝ => -sin u/2) := by fun_prop
      have a := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simp only [sin_zero, neg_zero, zero_div] at a
      apply a.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      have : u ≠ 0 := hu
      field_simp
    have v := HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall d) (Eventually.of_forall q)
      (by filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_ne_zero two_ne_zero hu)
      (by simpa using (d 0).continuousAt.continuousWithinAt.tendsto (s := ({0}ᶜ : Set ℝ)))
      (by simpa using (q 0).continuousAt.continuousWithinAt.tendsto (s := ({0}ᶜ : Set ℝ))) l
    unfold R
    simpa using v
  unfold R
  fun_prop (disch := positivity)

lemma localH (x : ℝ) (h : |x| < 1) :
    H x = π * R (π*x) / sinc (π*x) - ∑' j, term x j := by
  have a : ∀ j, frac x j = term x j := fun j => localPair j (by
    have : 0 ≤ (j:ℝ) := by positivity
    linarith)
  unfold H G
  rw [funext a, ← sub_sub]
  by_cases e : x = 0
  · simp [e, R, cot_eq_cos_div_sin]
  have g : good x := by
    intro n en
    rw [en] at h
    have k : |n| < 1 := by exact_mod_cast h
    have : n = 0 := by have := abs_lt.mp k; omega
    simp [this] at en
    exact e en
  have := sin_ne g
  rw [cot_eq_cos_div_sin, R, sinc_of_ne_zero (mul_ne_zero pi_ne_zero e)]
  congr 1
  field_simp


set_option maxHeartbeats 600000 in
lemma localCont : ContinuousOn H {t : ℝ | |t| < 3/4} := by
  let s := {t : ℝ | |t| < 3/4}
  have bound : ∀ t ∈ s, ∀ j : ℕ, t^2 < ((j:ℝ)+1)^2 := by
    intro t ht j
    have k : |t| < 3/4 := ht
    have u : 0 ≤ (j:ℝ) := by positivity
    nlinarith [sq_abs t, abs_nonneg t]
  have hc : ContinuousOn (fun t => ∑' j, term t j) s := by
    have g : good (3/4) := by
      intro n hn
      have a : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
      have b : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
      omega
    refine continuousOn_tsum (f := fun j t => term t j) ?_ (summ g).norm ?_
    · intro j
      unfold term
      exact (by fun_prop : Continuous (fun t : ℝ => 2*t)).continuousOn.div (by fun_prop)
        (fun t ht => (sub_neg.mpr (bound t ht j)).ne)
    intro j t ht
    have h : |t| < 3/4 := ht
    have a := bound t ht j
    have b : (3/4:ℝ)^2 < ((j:ℝ)+1)^2 := by
      have : 0 ≤ (j:ℝ) := by positivity
      nlinarith
    simp only [term, norm_div, Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_two : (0:ℝ)<2),
      abs_of_pos (by norm_num : (0:ℝ)<3/4), abs_of_neg (sub_neg.mpr a),
      abs_of_neg (sub_neg.mpr b), neg_sub]
    have := sub_pos.mpr b
    apply div_le_div₀ (by norm_num) (mul_le_mul_of_nonneg_left h.le zero_le_two) this
    nlinarith [sq_abs t, abs_nonneg t]
  have loc : ContinuousOn H s := by
    have d : ∀ t ∈ s, sinc (π*t) ≠ 0 := by
      intro t ht
      by_cases e : t = 0
      · simp [e]
      have h : |t| < 3/4 := ht
      rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero e)]
      refine div_ne_zero (sin_ne ?_) (mul_ne_zero pi_ne_zero e)
      intro n en
      have k : |(n:ℝ)| < 1 := by rw [← en]; linarith
      have u : |n| < 1 := by exact_mod_cast k
      have : n = 0 := by have := abs_lt.mp u; omega
      exact e (by simpa [this] using en)
    have r : Continuous (fun t => π*R (π*t)) :=
      continuous_const.mul (regular.comp (continuous_const.mul continuous_id))
    have sc : Continuous (fun t : ℝ => sinc (π*t)) := continuous_sinc.comp (continuous_const.mul continuous_id)
    apply ((r.continuousOn.div sc.continuousOn d).sub hc).congr
    intro t ht
    exact localH t (lt_trans ht (by norm_num : (3/4:ℝ)<1))
  exact loc

lemma contH : Continuous H := by
  let s := {t : ℝ | |t| < 3/4}
  have loc : ContinuousOn H s := localCont
  apply continuous_iff_continuousAt.mpr
  intro x
  have p : x - round x ∈ s := lt_of_le_of_lt (abs_sub_round x) (by norm_num : (1/2:ℝ)<3/4)
  have o : IsOpen s := isOpen_lt continuous_abs continuous_const
  have a : ContinuousAt (fun y : ℝ => y - round x) x := by fun_prop
  have b := (loc.continuousAt (o.mem_nhds p)).comp (f := fun y : ℝ => y - round x) a
  have e : ∀ y : ℝ, H (y - round x) = H y := fun y => by
    simpa using periodicH.sub_zsmul_eq (x := y) (round x)
  simpa only [Function.comp_def, e] using b

lemma vanishes (y : ℝ) : H y = 0 := by
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    contH.continuousOn
  have upper : ∀ z, H z ≤ H x := by
    intro z
    obtain ⟨w, hw, e⟩ := periodicH.exists_mem_Ico₀ zero_lt_one z
    rw [e]
    exact hm (Ico_subset_Icc_self hw)
  have eq : ∀ n : ℕ, H (x/2^n) = H x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← div_div]
      linarith [halveH (x/2^n), upper (x/2^n/2), upper ((x/2^n+1)/2)]
  have l : Tendsto (fun n : ℕ => x/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have z : H x = H 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n => (eq n).symm) ((contH.tendsto 0).comp l)
  have k := oddH 0
  rw [neg_zero] at k
  linarith [upper y, upper (-y), oddH y]

/-- ana.gamma.cotangent.proof-by-doubling -/
theorem doubling {x : ℝ} (h : good x) : conclusion x := by
  have e := vanishes x
  unfold H G at e
  rw [funext (frac_eq h)] at e
  apply finish h
  rw [show π*cot (π*x)-1/x = ∑' j, term x j by linarith]
  exact (summ h).hasSum

end Arche.Lessons.GammaFunction.Cotangent

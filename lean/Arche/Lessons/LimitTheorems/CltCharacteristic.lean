import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.CltCharacteristic

open Complex
open scoped Real

def rem (x : ℝ) : ℂ := exp (I*x) - 1 - I*x + (x:ℂ)^2/2

set_option maxHeartbeats 400000 in
lemma remainder (x : ℝ) : ‖rem x‖ ≤ min (x^2) (|x|^3) := by
  let a := I*(x:ℂ)
  let F (u : ℝ) := (1 + u*a)*exp (a*(1-u)) + (u:ℂ)^2*a^2/2
  let D (u : ℝ) := -(u:ℂ)*a^2*(exp (a*(1-u))-1)
  have der (u : ℝ) : HasDerivAt F (D u) u := by
    have hu : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 u := by
      simpa using (hasDerivAt_id' u).ofReal_comp
    convert (((hu.mul_const a).const_add 1).mul
      (((hu.const_sub 1).const_mul a).cexp)).add
        (((hu.pow 2).mul_const (a^2)).div_const 2) using 1
    unfold D
    ring
  have E : (∫ u in (0:ℝ)..1, D u) = -rem x := by
    have hd : Continuous D := by
      have j : Continuous (fun u : ℝ => (u:ℂ)) := Complex.continuous_ofReal
      exact (j.neg.mul continuous_const).mul
        ((continuous_const.mul (continuous_const.sub j)).cexp.sub continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := D) (fun u _ => der u)
      (hd.intervalIntegrable _ _)]
    simp [F,rem,a,mul_pow,I_sq]
    ring
  let c := min 2 |x|
  have hc : 0 ≤ c := le_min (by norm_num) (abs_nonneg _)
  have bound (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) : ‖D u‖ ≤ u * (x^2*c) := by
    have h : ‖exp (a*(1-u))-1‖ ≤ c := by
      rw [show a*(1-u) = I*((x*(1-u):ℝ):ℂ) by push_cast; unfold a; ring]
      apply le_min
      · refine (norm_sub_le _ _).trans ?_
        simp [Complex.norm_exp]; norm_num
      · refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2)]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hu.1])
    unfold D
    rw [norm_mul,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hu.1,show ‖a‖ = |x| by simp [a],sq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) hu.1.le
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (show (0:ℝ) ≤ 1 by norm_num) (g := fun u => u * (x^2*c))
    (Eventually.of_forall bound) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [E,norm_neg,intervalIntegral.integral_mul_const,integral_id] at h
  norm_num at h
  refine h.trans (le_min ?_ ?_)
  · nlinarith [mul_le_mul_of_nonneg_left (show c ≤ 2 from min_le_left _ _) (sq_nonneg x)]
  · nth_rw 1 [← sq_abs x]
    nlinarith [mul_le_mul_of_nonneg_left (show c ≤ |x| from min_le_right _ _) (sq_nonneg |x|),
      pow_nonneg (abs_nonneg x) 3]

lemma powers {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖z^n-w^n‖ ≤ n * ‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z^(n+1)-w^(n+1) = (z^n-w^n)*z+w^n*(z-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma scaled (n : ℕ) (y : ℝ) :
    ‖(n:ℂ)*rem ((√n)⁻¹*y)‖ ≤ min (y^2) (|y|^3 / √n) := by
  by_cases hn : n = 0
  · simp [hn,sq_nonneg]
  have h : 0 < (n:ℝ) := by positivity
  have hs := Real.sq_sqrt h.le
  rw [norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (remainder _) h.le).trans ?_
  rw [mul_min_of_nonneg _ _ h.le, abs_mul,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply le_of_eq
  congr 1
  · rw [mul_pow,inv_pow,hs]; field_simp
  · rw [mul_pow,inv_pow,pow_succ (√n) 2,hs]; field_simp

set_option maxHeartbeats 600000 in
lemma expansion {X : Ω → ℝ} (m : Measurable X) (lp : MemLp X 2 P)
    (h0 : P[X] = 0) (h1 : P[X^2] = 1) (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℂ) * (charFun (P.map X) ((√n)⁻¹*t) - 1 +
      (t:ℂ)^2/(2*n))) atTop (𝓝 0) := by
  let R (n : ℕ) (ω : Ω) := (n:ℂ)*rem ((√n)⁻¹*(t*X ω))
  have hi : Integrable X P := memLp_one_iff_integrable.mp (lp.mono_exponent (by simp))
  have hi2 : Integrable (fun ω => X ω ^ 2) P :=
    (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp lp
  have lim : Tendsto (fun n => ∫ ω, R n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0:ℂ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => (t*X ω)^2)
    · intro n; unfold R rem; fun_prop
    · simp_rw [mul_pow]; exact hi2.const_mul _
    · exact fun n => Eventually.of_forall fun ω => (scaled n (t*X ω)).trans (min_le_left _ _)
    · apply Eventually.of_forall
      intro ω
      exact squeeze_zero_norm (fun n => (scaled n (t*X ω)).trans (min_le_right _ _))
        (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  rw [integral_zero] at lim
  apply lim.congr'
  filter_upwards with n
  let u := (√n)⁻¹*t
  let A (ω : Ω) := exp (u * (X ω:ℂ) * I)
  have ia : Integrable A P := by
    apply Integrable.of_bound (by unfold A; fun_prop) 1
    filter_upwards with ω
    simp [A,Complex.norm_exp]
  have eq (ω : Ω) : R n ω = (n:ℂ) * (A ω - 1 - I*u*(X ω:ℂ) +
      (u:ℂ)^2/2*((X ω^2:ℝ):ℂ)) := by
    unfold R rem A u
    push_cast
    ring_nf
  simp_rw [eq]
  have ib : Integrable (fun ω => A ω - 1) P := ia.sub (integrable_const _)
  have ic : Integrable (fun ω => A ω - 1 - I*u*(X ω:ℂ)) P :=
    ib.sub (hi.ofReal.const_mul _)
  have iq : (∫ ω, ((X ω ^ 2 : ℝ):ℂ) ∂P) = 1 := by
    rw [integral_complex_ofReal, show (∫ ω, X ω ^ 2 ∂P) = 1 from h1]; simp
  erw [integral_const_mul, integral_add ic (hi2.ofReal.const_mul _),
    integral_sub ib (hi.ofReal.const_mul _),
    integral_sub ia (integrable_const _), integral_const_mul,integral_const_mul,
    integral_complex_ofReal (f := X), iq, h0, integral_const,probReal_univ,one_smul,
    charFun_apply_real,integral_map m.aemeasurable (by fun_prop)]
  unfold A u
  push_cast
  rw [mul_pow,inv_pow,← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

lemma expError (b : ℂ) :
    Tendsto (fun n : ℕ => (n:ℂ)*(exp (b/n) - 1 - b/n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => ‖b‖ / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm' (a := fun n : ℕ => ‖b‖^2 / (n:ℝ))
  · filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hp
    rw [norm_mul,Complex.norm_natCast]
    have h : ‖b/(n:ℂ)‖ ≤ 1 := by rw [norm_div,Complex.norm_natCast]; exact hn.le
    refine (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le h)
      (Nat.cast_nonneg n)).trans ?_
    rw [norm_div,Complex.norm_natCast]
    apply le_of_eq
    field_simp
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma standard {X : ℕ → Ω → ℝ} (m : ∀ i, Measurable (X i)) (lp : MemLp (X 0) 2 P)
    (h0 : P[X 0] = 0) (h1 : P[X 0^2] = 1) (ind : iIndepFun X P)
    (same : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω => (√n)⁻¹ * ∑ k ∈ Finset.range n, X k ω)
      atTop id (fun _ => P) (gaussianReal 0 1) where
  forall_aemeasurable n := by fun_prop
  tendsto := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    let b := -(t:ℂ)^2/2
    let z (n : ℕ) := charFun (P.map (X 0)) ((√n)⁻¹*t)
    have hz := expansion (m 0) lp h0 h1 t
    have err : Tendsto (fun n : ℕ => (n:ℂ)*(z n - exp (b/n))) atTop (𝓝 0) := by
      have e := hz.sub (expError b)
      rw [sub_zero] at e
      apply e.congr'
      filter_upwards with n
      unfold b z
      ring
    have lim : Tendsto (fun n => z n ^ n) atTop (𝓝 (exp b)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _ (by simpa using err.norm)
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hw : ‖exp (b/n)‖ ≤ 1 := by
        rw [Complex.norm_exp,Real.exp_le_one_iff]
        rw [show b/n = ((-(t^2)/2/(n:ℝ):ℝ):ℂ) by unfold b; push_cast; rfl, ofReal_re]
        exact div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)) (by positivity)
      have eq : exp (b/n)^n = exp b := by
        rw [← Complex.exp_natCast_mul,mul_div_cancel₀ _ (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne')]
      rw [← eq]
      exact powers (norm_charFun_le_one _) hw n
    rw! [Measure.map_id]
    simpa [charFun_inv_sqrt_mul_sum ind same,charFun_gaussianReal,z,b,neg_div] using lim

def S (X : ℕ → Ω → ℝ) (m s : ℝ) (n : ℕ) (ω : Ω) :=
  (∑ i ∈ Finset.range n, X i ω - n*m) / (s*√n)

/-- prob.limits.clt.proof-by-characteristic-functions. Standardise, expand and compare powers. -/
theorem clt {X : ℕ → Ω → ℝ} (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X P) (same : ∀ i, IdentDistrib (X i) (X 0) P P)
    {m s : ℝ} (hs : 0 < s) (mean : P[X 0] = m)
    (variance : (∫ ω, (X 0 ω - m)^2 ∂P) = s^2) :
    TendstoInDistribution (S X m s) atTop id (fun _ => P) (gaussianReal 0 1) ∧
    ∀ a b : ℝ, a < b → Tendsto (fun n => P.real {ω | a < S X m s n ω ∧ S X m s n ω ≤ b})
      atTop (𝓝 (∫ x in Ioc a b, gaussianPDFReal 0 1 x)) := by
  let Y (i : ℕ) (ω : Ω) := (X i ω - m)/s
  have my (i : ℕ) : Measurable (Y i) := by unfold Y; fun_prop
  have iv : Integrable (fun ω => (X 0 ω - m)^2) P := by
    by_contra hn
    rw [integral_undef hn] at variance
    exact (sq_pos_of_pos hs).ne variance
  have lp : MemLp (Y 0) 2 P := by
    apply (memLp_two_iff_integrable_sq (my 0).aestronglyMeasurable).mpr
    simp only [Y,div_pow]; exact iv.div_const _
  have ix : Integrable (X 0) P := by
    have i := (memLp_two_iff_integrable_sq (f := fun ω => X 0 ω - m)
      (by fun_prop)).mpr iv
    have j : Integrable (fun ω => X 0 ω - m + m) P := (memLp_one_iff_integrable.mp (i.mono_exponent (by simp))).add
      (integrable_const m)
    simpa using j
  have zero : P[Y 0] = 0 := by
    unfold Y
    rw [integral_div,integral_sub ix (integrable_const _),mean]; simp
  have one : P[Y 0 ^ 2] = 1 := by
    simp only [Y,Pi.pow_apply,div_pow]
    rw [integral_div,variance,div_self (by positivity)]
  have l := standard my lp zero one
    (ind.comp (fun _ x => (x-m)/s) (by fun_prop))
    (fun i => (same i).comp (u := fun x => (x-m)/s) (by fun_prop))
  have eq : (fun (n : ℕ) ω => (√n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω) = S X m s := by
    funext n ω
    unfold Y S
    rw [← Finset.sum_div,Finset.sum_sub_distrib]
    simp [div_eq_mul_inv]; ring
  rw [eq] at l
  refine ⟨l,fun a b hab => ?_⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    l.tendsto (E := Ioc a b) (by simp [frontier_Ioc hab]; exact (Set.finite_singleton b |>.insert a).measure_zero _)
  change Tendsto (fun n => P.map (S X m s n) (Ioc a b)) atTop
    (𝓝 ((gaussianReal 0 1).map id (Ioc a b))) at h
  rw [Measure.map_id] at h
  have ht := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  simp only [Function.comp_def,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))] at ht
  apply ht.congr'
  filter_upwards with n
  rw [Measure.map_apply (by unfold S; fun_prop) measurableSet_Ioc]
  rfl

end Arche.Lessons.LimitTheorems.CltCharacteristic

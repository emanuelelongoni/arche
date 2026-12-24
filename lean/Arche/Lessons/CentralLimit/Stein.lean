import Mathlib
import Arche.Lessons.LimitTheorems.Weak
import Arche.Lessons.LimitTheorems.CltReplacement

open MeasureTheory ProbabilityTheory Filter Set Topology Real
noncomputable section
namespace Arche.Lessons.CentralLimit.Stein

/-- The law of `Z`. -/
abbrev G : Measure ℝ := gaussianReal 0 1

def w (x : ℝ) := exp (-x^2/2)

lemma w_pos (x : ℝ) : 0 < w x := exp_pos _

lemma w_cont : Continuous w := by unfold w; fun_prop

lemma w_int : Integrable w := by
  refine (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).congr
    (Eventually.of_forall fun x => ?_)
  simp only [w]; congr 1; ring

lemma w_der (x : ℝ) : HasDerivAt w (-x * w x) x := by
  unfold w
  convert (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp using 1
  simp; ring

lemma mean_eq (g : ℝ → ℝ) : (∫ x, g x ∂G) = (√(2*π))⁻¹ * ∫ x, g x * w x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp [gaussianPDFReal,w]; ring

/-- `f` is a bounded function with a continuous derivative that solves the equation for `h`. -/
def Sol (h f : ℝ → ℝ) := (∃ B, ∀ x, |f x| ≤ B) ∧ ContDiff ℝ 1 f ∧
  ∀ x, deriv f x - x * f x = h x - ∫ y, h y ∂G

section
variable {k : ℝ → ℝ} {c : ℝ}

lemma kw_int (hk : Continuous k) (hc : ∀ x, |k x| ≤ c) : Integrable (fun x => k x * w x) :=
  w_int.bdd_mul hk.aestronglyMeasurable (Eventually.of_forall hc)

/-- The first formula. -/
def sol (k : ℝ → ℝ) (x : ℝ) := exp (x^2/2) * ∫ t in Iic x, k t * w t

/-- Step 1: the second formula. -/
lemma second (hk : Continuous k) (hc : ∀ x, |k x| ≤ c) (h0 : (∫ x, k x * w x) = 0) (x : ℝ) :
    sol k x = - (exp (x^2/2) * ∫ t in Ioi x, k t * w t) := by
  have i := kw_int hk hc
  have e := intervalIntegral.integral_Iic_add_Ioi (i.integrableOn (s := Iic x)) i.integrableOn
  rw [h0] at e
  rw [sol,eq_neg_of_add_eq_zero_left e]; ring

lemma ww (x : ℝ) : exp (x^2/2) * w x = 1 := by
  rw [w,← exp_add]; simp [neg_div]

/-- Step 1: the product rule. -/
lemma sol_der (hk : Continuous k) (hc : ∀ x, |k x| ≤ c) (x : ℝ) :
    HasDerivAt (sol k) (x * sol k x + k x) x := by
  have i := kw_int hk hc
  have hm : Continuous fun t => k t * w t := hk.mul w_cont
  have d : HasDerivAt (fun x => ∫ t in Iic x, k t * w t) (k x * w x) x := by
    have e : (fun x => ∫ t in Iic x, k t * w t) =
        fun x => (∫ t in Iic 0, k t * w t) + ∫ t in (0:ℝ)..x, k t * w t := by
      funext y
      rw [← intervalIntegral.integral_Iic_sub_Iic i.integrableOn i.integrableOn]; ring
    rw [e]
    exact (intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable _ _)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt).const_add _
  have a : HasDerivAt (fun x : ℝ => exp (x^2/2)) (exp (x^2/2) * x) x := by
    convert (((hasDerivAt_id' x).pow 2).div_const 2).exp using 1
    simp
  refine (show HasDerivAt (sol k) _ x from a.mul d).congr_deriv ?_
  unfold sol
  linear_combination (k x) * ww x

/-- Step 2: the substitution `t = x + s` and the two estimates. -/
lemma tail {x : ℝ} (hx : 0 ≤ x) :
    exp (x^2/2) * (∫ t in Ioi x, w t) ≤ 2 ∧ x * (exp (x^2/2) * ∫ t in Ioi x, w t) ≤ 1 := by
  have sub : exp (x^2/2) * (∫ t in Ioi x, w t) = ∫ s in Ioi (0:ℝ), exp (-x*s - s^2/2) := by
    have e := (measurePreserving_add_right volume x).setIntegral_preimage_emb
      (measurableEmbedding_addRight x) w (Ioi x)
    have p : (fun s : ℝ => s + x) ⁻¹' Ioi x = Ioi 0 := by ext; simp
    rw [p] at e
    rw [← e,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    rw [w,← exp_add]; congr 1; ring
  have i1 : IntegrableOn w (Ioi 0) := w_int.integrableOn
  have i0 : IntegrableOn (fun s => exp (-x*s - s^2/2)) (Ioi 0) := by
    apply i1.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_of_nonneg (exp_pos _).le,w]
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg hx (le_of_lt hs)])
  rw [sub]
  constructor
  · refine (setIntegral_mono_on i0 i1 measurableSet_Ioi fun s hs => ?_).trans ?_
    · exact exp_le_exp.mpr (by nlinarith [mul_nonneg hx (le_of_lt hs)])
    · have e := integral_gaussian_Ioi (1/2)
      have e' : (∫ s in Ioi (0:ℝ), w s) = √(π/(1/2))/2 := by
        rw [← e]; congr 1; funext s; rw [w]; congr 1; ring
      rw [e',div_le_iff₀ two_pos,sqrt_le_left (by norm_num)]
      nlinarith [pi_le_four]
  · rcases hx.eq_or_lt with rfl|hp
    · simp
    have i2 : IntegrableOn (fun s => exp (-x*s)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0
    have e := integral_exp_mul_Ioi (neg_neg_of_pos hp) 0
    have l := setIntegral_mono_on i0 i2 measurableSet_Ioi fun s _ =>
      exp_le_exp.mpr (by nlinarith [sq_nonneg s] : -x*s - s^2/2 ≤ -x*s)
    rw [e] at l
    refine (mul_le_mul_of_nonneg_left l hx).trans (le_of_eq ?_)
    simp; field_simp

/-- Step 2 on the side where the formula has the short integral. -/
lemma right (hk : Continuous k) (hc : ∀ x, |k x| ≤ c) {x : ℝ} (hx : 0 ≤ x) :
    |exp (x^2/2) * ∫ t in Ioi x, k t * w t| ≤ 2*c ∧
    |x * (exp (x^2/2) * ∫ t in Ioi x, k t * w t)| ≤ c := by
  have cp := (abs_nonneg _).trans (hc 0)
  have b : |∫ t in Ioi x, k t * w t| ≤ c * ∫ t in Ioi x, w t := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono (kw_int hk hc).abs.integrableOn
      (w_int.const_mul c).integrableOn fun t => ?_)
    simp only [abs_mul,abs_of_pos (w_pos t)]
    exact mul_le_mul_of_nonneg_right (hc t) (w_pos t).le
  have b' : |exp (x^2/2) * ∫ t in Ioi x, k t * w t| ≤
      c * (exp (x^2/2) * ∫ t in Ioi x, w t) := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left b (exp_pos (x^2/2)).le]
  obtain ⟨p,q⟩ := tail hx
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left p cp]
  · rw [abs_mul,abs_of_nonneg hx]
    nlinarith [mul_le_mul_of_nonneg_left q cp,mul_le_mul_of_nonneg_left b' hx]

/-- Step 2: both bounds, for `x ≤ 0` from the first formula by reflection. -/
lemma bounds (hk : Continuous k) (hc : ∀ x, |k x| ≤ c) (h0 : (∫ x, k x * w x) = 0) (x : ℝ) :
    |sol k x| ≤ 2*c ∧ |x * sol k x| ≤ c := by
  rcases le_total 0 x with hx|hx
  · rw [second hk hc h0,mul_neg,abs_neg,abs_neg]
    exact right hk hc hx
  · have r := right (hk.comp continuous_neg) (fun y => hc (-y)) (neg_nonneg.mpr hx)
    have e : (∫ t in Ioi (-x), (k ∘ Neg.neg) t * w t) = ∫ t in Iic x, k t * w t := by
      have e := integral_comp_neg_Ioi (-x) (fun t => k t * w t)
      rw [neg_neg] at e
      rw [← e]; congr 1; funext t; simp [w]
    rw [e,neg_sq,neg_mul,abs_neg] at r
    exact r

end

section
variable {h : ℝ → ℝ} {c : ℝ}

/-- The mean is subtracted, so the whole integral is zero. -/
lemma centred (hh : Continuous h) (hc : ∀ x, |h x - ∫ y, h y ∂G| ≤ c) :
    (∫ x, (h x - ∫ y, h y ∂G) * w x) = 0 := by
  have i : Integrable (fun x => h x - ∫ y, h y ∂G) G :=
    Integrable.of_bound (by fun_prop) c (Eventually.of_forall hc)
  have j : Integrable h G := by
    refine (i.add (integrable_const (∫ y, h y ∂G))).congr (Eventually.of_forall fun x => ?_)
    simp
  have e := mean_eq (fun x => h x - ∫ y, h y ∂G)
  rw [integral_sub j (integrable_const _)] at e
  simp only [integral_const,probReal_univ,one_smul,sub_self] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)

/-- Step 1: the formula gives a solution. -/
lemma exists_sol (hh : Continuous h) (hc : ∀ x, |h x - ∫ y, h y ∂G| ≤ c) :
    Sol h (sol fun x => h x - ∫ y, h y ∂G) := by
  have hk : Continuous fun x => h x - ∫ y, h y ∂G := by fun_prop
  have d := sol_der hk hc
  have hd : deriv (sol fun x => h x - ∫ y, h y ∂G) = fun x =>
      x * sol (fun x => h x - ∫ y, h y ∂G) x + (h x - ∫ y, h y ∂G) := funext fun x => (d x).deriv
  have df : Differentiable ℝ (sol fun x => h x - ∫ y, h y ∂G) := fun x => (d x).differentiableAt
  refine ⟨⟨2*c,fun x => (bounds hk hc (centred hh hc) x).1⟩,contDiff_one_iff_deriv.mpr ⟨df,?_⟩,
    fun x => ?_⟩
  · rw [hd]; exact (continuous_id.mul df.continuous).add hk
  · rw [hd]; ring

/-- Step 1: two bounded solutions differ by a multiple of `exp (x²/2)`, which is zero. -/
lemma unique {f f₁ : ℝ → ℝ} (hf : Sol h f) (hf₁ : Sol h f₁) : f = f₁ := by
  obtain ⟨⟨A,hA⟩,cf,ef⟩ := hf
  obtain ⟨⟨B,hB⟩,cg,eg⟩ := hf₁
  have d (x : ℝ) : HasDerivAt (fun x => (f x - f₁ x) * w x) 0 x := by
    convert ((cf.differentiable one_ne_zero x).hasDerivAt.sub
      (cg.differentiable one_ne_zero x).hasDerivAt).mul (w_der x) using 1
    change 0 = (deriv f x - deriv f₁ x) * w x + (f x - f₁ x) * (-x * w x)
    linear_combination (-w x) * (ef x - eg x)
  have con (x : ℝ) : (f x - f₁ x) * w x = (f 0 - f₁ 0) * w 0 :=
    is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) x 0
  have lim : Tendsto w atTop (𝓝 0) := by
    unfold w
    apply tendsto_exp_atBot.comp
    have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const two_pos
    simpa only [neg_div,Function.comp_def] using tendsto_neg_atTop_atBot.comp this
  have z : (f 0 - f₁ 0) * w 0 = 0 := by
    have l : Tendsto (fun x => (f x - f₁ x) * w x) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun x => (A+B) * w x) _ (by simpa using lim.const_mul (A+B))
      intro x
      rw [norm_mul,Real.norm_eq_abs,norm_of_nonneg (w_pos x).le]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hA x) (hB x)))
        (w_pos x).le
    simp_rw [con] at l
    exact tendsto_nhds_unique tendsto_const_nhds l
  funext x
  have := con x
  rw [z] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (w_pos x).ne')

/-- Step 2: part (b). -/
lemma partB (hh : Continuous h) (hc : ∀ x, |h x - ∫ y, h y ∂G| ≤ c) {f : ℝ → ℝ}
    (hf : Sol h f) (x : ℝ) : |f x| ≤ 2*c ∧ |x * f x| ≤ c ∧ |deriv f x| ≤ 2*c := by
  have hk : Continuous fun x => h x - ∫ y, h y ∂G := by fun_prop
  obtain ⟨p,q⟩ := bounds hk hc (centred hh hc) x
  rw [← unique hf (exists_sol hh hc)] at p q
  refine ⟨p,q,?_⟩
  rw [show deriv f x = x * f x + (h x - ∫ y, h y ∂G) by linarith [hf.2.2 x]]
  exact (abs_add_le _ _).trans (by linarith [hc x])

/-- The mean value theorem with the bound for the derivative. -/
lemma lip {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ} (hB : ∀ x, |deriv f x| ≤ B) (x y : ℝ) :
    |f (x+y) - f x| ≤ B * |y| := by
  simpa using convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hB x) (mem_univ x) (mem_univ (x+y))

/-- Step 3: the three terms of a difference of values of the derivative. -/
lemma change (hh : Continuous h) (hc : ∀ x, |h x - ∫ y, h y ∂G| ≤ c) {f : ℝ → ℝ}
    (hf : Sol h f) (x y : ℝ) :
    |deriv f (x+y) - deriv f x| ≤ |y| * (2*c + 2*c*|x|) + |h (x+y) - h x| := by
  have e : deriv f (x+y) - deriv f x =
      y * f (x+y) + x * (f (x+y) - f x) + (h (x+y) - h x) := by
    linear_combination hf.2.2 (x+y) - hf.2.2 x
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _)
  rw [abs_mul,abs_mul]
  have a := mul_le_mul_of_nonneg_left (partB hh hc hf (x+y)).1 (abs_nonneg y)
  have b := mul_le_mul_of_nonneg_left (lip hf.2.1 (fun x => (partB hh hc hf x).2.2) x y)
    (abs_nonneg x)
  nlinarith

end

/-- The test functions of part (d). -/
def Test (f : ℝ → ℝ) := ContDiff ℝ 1 f ∧ (∃ B, ∀ x, |f x| ≤ B) ∧ (∃ B, ∀ x, |deriv f x| ≤ B) ∧
  ∃ B, ∀ x, |x * f x| ≤ B

/-- Step 4: the normal law satisfies the equation. -/
lemma normal {f : ℝ → ℝ} (hf : Test f) : (∫ x, (deriv f x - x * f x) ∂G) = 0 := by
  obtain ⟨cf,⟨A,hA⟩,⟨B,hB⟩,⟨C,hC⟩⟩ := hf
  have cd := cf.continuous_deriv le_rfl
  have ck : Continuous fun x => deriv f x - x * f x := cd.sub (continuous_id.mul cf.continuous)
  have d (x : ℝ) : HasDerivAt (fun x => f x * w x) ((deriv f x - x * f x) * w x) x := by
    convert (cf.differentiable one_ne_zero x).hasDerivAt.mul (w_der x) using 1
    ring
  rw [mean_eq,integral_eq_zero_of_hasDerivAt_of_integrable d
    (kw_int ck (fun x => (abs_sub _ _).trans (add_le_add (hB x) (hC x))))
    (kw_int cf.continuous hA),mul_zero]

/-- prob.central-limit.stein.proof. Integrate from the side where little mass lies. -/
theorem stein {h : ℝ → ℝ} (hh : Continuous h) {c : ℝ} (hc : ∀ x, |h x - ∫ y, h y ∂G| ≤ c) :
    (∃! f, Sol h f) ∧
    (∀ f, Sol h f → ∀ x, |f x| ≤ 2*c ∧ |x * f x| ≤ c ∧ |deriv f x| ≤ 2*c) ∧
    (∀ f, Sol h f → ∀ L, (∀ x y, |h x - h y| ≤ L * |x-y|) →
      ∀ x y, |deriv f (x+y) - deriv f x| ≤ |y| * (2*c + 2*c*|x| + L)) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ},
      Measurable W →
      (P.map W = G ↔ ∀ f, Test f → (∫ ω, (deriv f (W ω) - W ω * f (W ω)) ∂P) = 0) := by
  refine ⟨⟨_,exists_sol hh hc,fun f hf => unique hf (exists_sol hh hc)⟩,
    fun f hf => partB hh hc hf,fun f hf L hL x y => ?_,?_⟩
  · refine (change hh hc hf x y).trans ?_
    have := hL (x+y) x
    rw [add_sub_cancel_left] at this
    linarith
  · intro Ω _ P _ W mW
    have : IsProbabilityMeasure (P.map W) :=
      ⟨by rw [Measure.map_apply mW MeasurableSet.univ]; simp⟩
    have tr (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) : (∫ ω, (deriv f (W ω) - W ω * f (W ω)) ∂P) =
        ∫ x, (deriv f x - x * f x) ∂(P.map W) :=
      (integral_map mW.aemeasurable ((hf.continuous_deriv le_rfl).sub
        (continuous_id.mul hf.continuous)).aestronglyMeasurable).symm
    constructor
    · intro e f hf
      rw [tr f hf.1,e,normal hf]
    · intro H
      have tests : LimitTheorems.Weak.Tests (fun _ => P.map W) G Continuous := by
        rintro g hg ⟨b,hb⟩
        obtain ⟨c,hc⟩ : ∃ c, ∀ x, |g x - ∫ y, g y ∂G| ≤ c :=
          ⟨b + |∫ y, g y ∂G|,fun x => (abs_sub _ _).trans (add_le_add_left (hb x) _)⟩
        have s := exists_sol hg hc
        have z := H _ ⟨s.2.1,s.1,⟨_,fun x => (partB hg hc s x).2.2⟩,
          ⟨_,fun x => (partB hg hc s x).2.1⟩⟩
        rw [tr _ s.2.1] at z
        simp_rw [s.2.2] at z
        rw [integral_sub (Integrable.of_bound hg.aestronglyMeasurable b (Eventually.of_forall hb))
          (integrable_const _)] at z
        simp only [integral_const,probReal_univ,one_smul] at z
        change Tendsto (fun _ => ∫ x, g x ∂(P.map W)) _ _
        rw [sub_eq_zero.mp z]
        exact tendsto_const_nhds
      have conv := (LimitTheorems.Weak.weak _ _).2.2
        ((LimitTheorems.Weak.weak _ _).2.1 tests)
      apply Measure.eq_of_cdf
      ext t
      exact tendsto_nhds_unique tendsto_const_nhds
        (conv t (LimitTheorems.CltReplacement.normalContinuous t))

end Arche.Lessons.CentralLimit.Stein

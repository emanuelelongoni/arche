import Mathlib
import Arche.Lessons.ComplexAnalysis.Zeros
import Arche.Lessons.RiemannIntegral.GaussianPolar

/-! Oscillating integrals whose phase is exactly a square: step 3 of
ana.asymptotics.stationary-phase.proof. -/

open MeasureTheory Complex Filter Topology Set Asymptotics
open scoped Real ContDiff

namespace Arche.Lessons.Asymptotics.SquarePhase
noncomputable section

/-! ### Smooth quotients -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A smooth function that is zero at `0` is `u • H u` with a smooth `H`. -/
lemma quotient {F : ℝ → E} (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0) :
    ∃ H : ℝ → E, ContDiff ℝ ∞ H ∧ ∀ u, F u = u • H u := by
  have hd : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  refine ⟨fun u => ∫ s in (0:ℝ)..1, deriv F (s*u), ?_, fun u => ?_⟩
  · exact ContDiff.parametric_intervalIntegral (f := fun p : ℝ × ℝ => deriv F (p.2*p.1))
      (hd.comp (contDiff_snd.mul contDiff_fst))
  · have der (s : ℝ) : HasDerivAt (fun s => F (s*u)) (u • deriv F (s*u)) s := by
      have h := ((hF.differentiable (by simp)) (s*u)).hasDerivAt.scomp s
        ((hasDerivAt_id s).mul_const u)
      simpa [Function.comp_def] using h
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s)
      ((continuous_const.smul (hd.continuous.comp (by fun_prop))).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul] at e
    rw [e]
    simp [h0]

/-! ### The bell curve with a complex exponent -/

def gaussian (a : ℂ) := ∫ t : ℝ, exp (-a * (t : ℂ)^2)

/-- The whole integral of the bell curve, from the certificate of ana.integral.gaussian. -/
lemma bell : (∫ t : ℝ, Real.exp (-(t^2))) = √π := by
  have hi : Integrable (fun t : ℝ => Real.exp (-(t^2))) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)
    RiemannIntegral.GaussianPolar.gaussian

/-- For a real exponent `a > 0` the integral is the root of `π/a`. -/
lemma realGaussian {a : ℝ} (ha : 0 < a) : gaussian a = ((π : ℂ) / a) ^ (1/2 : ℂ) := by
  have e : gaussian a = ↑(∫ t : ℝ, Real.exp (-((√a*t)^2))) := by
    unfold gaussian
    rw [← integral_complex_ofReal]
    congr 1
    funext t
    rw [mul_pow, Real.sq_sqrt ha.le]
    push_cast
    ring_nf
  rw [e, Measure.integral_comp_mul_left (fun t => Real.exp (-(t^2))), bell, smul_eq_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ha)), ← div_eq_inv_mul, ← Real.sqrt_div Real.pi_pos.le,
    Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
  push_cast
  rfl

lemma opening : IsOpen {a : ℂ | 0 < a.re} := isOpen_lt continuous_const continuous_re

lemma holomorphicGaussian : DifferentiableOn ℂ gaussian {a : ℂ | 0 < a.re} := by
  intro a ha
  obtain ⟨d, hd, hda⟩ := exists_between (show 0 < a.re from ha)
  have hi : Integrable (fun t : ℝ => t^2 * Real.exp (-d*t^2)) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hd (by norm_num : (-1:ℝ) < 2)
  have hs : {z : ℂ | d < z.re} ∈ 𝓝 a :=
    (isOpen_lt continuous_const continuous_re).mem_nhds hda
  unfold gaussian
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (t : ℝ) => exp (-z * (t : ℂ)^2))
    (F' := fun z (t : ℝ) => exp (-z * (t : ℂ)^2) * (-(t : ℂ)^2))
    hs (Eventually.of_forall fun z => Continuous.aestronglyMeasurable (by fun_prop))
    (integrable_cexp_neg_mul_sq ha) (Continuous.aestronglyMeasurable (by fun_prop))
    ?_ hi ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards with t
    intro z hz
    rw [norm_mul, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, sq_abs,
      norm_cexp_neg_mul_sq, mul_comm]
    gcongr
  · filter_upwards with t
    intro z _
    simpa using (((hasDerivAt_id' z).neg.mul_const ((t : ℂ)^2)).cexp)

lemma holomorphicRoot :
    DifferentiableOn ℂ (fun z : ℂ => ((π : ℂ) / z) ^ (1/2 : ℂ)) {a : ℂ | 0 < a.re} := by
  intro z hz
  change 0 < z.re at hz
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  apply DifferentiableAt.differentiableWithinAt
  apply ((differentiableAt_const (π:ℂ)).div differentiableAt_id hn).cpow_const
  left
  change 0 < ((π:ℂ) / z).re
  rw [div_re, ofReal_im, ofReal_re, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos Real.pi_pos hz) (normSq_pos.mpr hn)

/-- ana.asymptotics.stationary-phase.proof, step 3. The formula for real exponents continues
to the half plane by the certified identity theorem. -/
theorem complexGaussian {a : ℂ} (ha : 0 < a.re) : gaussian a = ((π : ℂ) / a) ^ (1/2 : ℂ) := by
  have lim : Tendsto (fun n : ℕ => (1:ℂ) + ((1/((n:ℝ)+1) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h := (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := (1:ℂ))).add h
  refine ComplexAnalysis.Zeros.identity opening
    ⟨⟨1, by simp⟩, (convex_halfSpace_re_gt 0).isPreconnected⟩ (show (1:ℂ) ∈ {a : ℂ | 0 < a.re} by simp)
    holomorphicGaussian holomorphicRoot (fun n : ℕ => (1:ℂ) + ((1/((n:ℝ)+1) : ℝ) : ℂ))
    (fun n => ?_) (fun n => ?_) lim (fun n => ?_) ha
  · change 0 < ((1:ℂ) + ((1/((n:ℝ)+1) : ℝ) : ℂ)).re
    rw [add_re, one_re, ofReal_re]
    positivity
  · have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    intro h
    exact this.ne' (by exact_mod_cast add_eq_left.mp h)
  · have h := realGaussian (a := 1 + 1/((n:ℝ)+1)) (by positivity)
    push_cast at h ⊢
    exact h

/-! ### The two parts of the integral -/

variable {ε : ℝ}

/-- The root at `1-εiλ`, compared with its value for large `λ`. -/
lemma root (he : ε = 1 ∨ ε = -1) :
    (fun l : ℝ => ((π:ℂ) / (1 - ε*I*l)) ^ (1/2 : ℂ) - √(π/l) * exp (ε*(I*π/4)))
      =O[atTop] (fun l => 1/l) := by
  let r := fun s : ℂ => ((s - ε*I)⁻¹) ^ (1/2 : ℂ)
  have e2 : (ε:ℂ)^2 = 1 := by rcases he with rfl|rfl <;> norm_num
  have ne : (ε:ℂ) ≠ 0 := by rintro h; simp [h] at e2
  have inv0 : ((0:ℂ) - ε*I)⁻¹ = ε*I := by
    rw [zero_sub, inv_eq_iff_eq_inv, ← mul_right_inj' (mul_ne_zero ne I_ne_zero),
      mul_inv_cancel₀ (mul_ne_zero ne I_ne_zero)]
    linear_combination (-(ε:ℂ)^2)*I_sq + e2
  have ex : (ε:ℂ)*I = exp (ε*(I*π/2)) := by
    rcases he with rfl|rfl
    · rw [ofReal_one, one_mul, one_mul, show I*(π:ℂ)/2 = π/2*I by ring, exp_pi_div_two_mul_I]
    · rw [ofReal_neg, ofReal_one, show (-1:ℂ)*(I*(π:ℂ)/2) = -π/2*I by ring,
        exp_neg_pi_div_two_mul_I]; ring
  have r0 : r 0 = exp (ε*(I*π/4)) := by
    change (((0:ℂ) - ε*I)⁻¹) ^ (1/2 : ℂ) = _
    have im : ((ε:ℂ)*(I*π/2)).im = ε*(π/2) := by
      rw [show (ε:ℂ)*(I*π/2) = ((ε*(π/2) : ℝ):ℂ)*I by push_cast; ring, im_ofReal_mul, I_im, mul_one]
    rw [inv0, ex, cpow_def_of_ne_zero (exp_ne_zero _), log_exp]
    · congr 1; ring
    · rw [im]; rcases he with rfl|rfl <;> linarith [Real.pi_pos]
    · rw [im]; rcases he with rfl|rfl <;> linarith [Real.pi_pos]
  have dr : DifferentiableAt ℂ r 0 := by
    apply DifferentiableAt.cpow_const
    · exact ((differentiableAt_id).sub_const _).inv (by
        simpa using mul_ne_zero ne I_ne_zero)
    · right
      rw [inv0]
      simpa using ne
  have li : Tendsto (fun l : ℝ => ((1/l : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h : Tendsto (fun l : ℝ => 1/l) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    exact ofReal_zero ▸ (continuous_ofReal.tendsto 0).comp h
  have big := (dr.hasDerivAt.isBigO_sub).comp_tendsto li
  have bd : (fun l : ℝ => ((√(π/l) : ℝ) : ℂ)) =O[atTop] (fun _ => (1:ℝ)) := by
    apply IsBigO.of_bound (√π)
    filter_upwards [eventually_ge_atTop 1] with l hl
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_one, mul_one]
    exact Real.sqrt_le_sqrt (div_le_self Real.pi_pos.le hl)
  have big' : (fun l : ℝ => r ((1/l : ℝ) : ℂ) - r 0) =O[atTop] (fun l : ℝ => 1/l) :=
    big.trans (isBigO_of_le _ fun l => by simp)
  have h := bd.mul big'
  refine (h.congr' ?_ ?_)
  · filter_upwards [eventually_gt_atTop 0] with l hl
    have hc : (l:ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    have split : (π:ℂ) / (1 - ε*I*l) = ((π/l : ℝ):ℂ) * (((1/l : ℝ):ℂ) - ε*I)⁻¹ := by
      have : (((1/l : ℝ):ℂ) - ε*I) = (1 - ε*I*l)/l := by push_cast; field_simp
      rw [this, inv_div]
      push_cast
      field_simp
    rw [split, ofReal_mul_cpow (by positivity), r0, mul_sub, Real.sqrt_eq_rpow,
      ofReal_cpow (by positivity)]
    push_cast
    rfl
  · filter_upwards with l
    simp

/-- Integrability of a continuous function with the decay of the bell curve. -/
lemma decay {f : ℝ → ℂ} (hf : Continuous f) {C R : ℝ}
    (h : ∀ u, R < |u| → ‖f u‖ ≤ C * Real.exp (-(u^2))) : Integrable f := by
  have hi : Integrable (fun t : ℝ => Real.exp (-(t^2))) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  refine hf.locallyIntegrable.integrable_of_isBigO_cocompact (g := fun t : ℝ => Real.exp (-(t^2)))
    (IsBigO.of_bound C ?_) (hi.integrableAtFilter _)
  have : ∀ᶠ u : ℝ in cocompact ℝ, R < ‖u‖ := tendsto_norm_cocompact_atTop.eventually_gt_atTop R
  filter_upwards [this] with u hu
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact h u hu

/-- ana.asymptotics.stationary-phase.proof, step 3. Write `G u = G 0 e^{-u²} + u H u`, integrate
the second part by parts and compute the first part. -/
theorem square (he : ε = 1 ∨ ε = -1) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {M : ℝ}
    (h0 : ∀ u, M < |u| → G u = 0) :
    (fun l : ℝ => (∫ u : ℝ, G u * exp (ε*I*l*u^2)) - G 0 * (√(π/l) * exp (ε*(I*π/4))))
      =O[atTop] (fun l => 1/l) := by
  have eI : (ε:ℂ)*I ≠ 0 := by rcases he with rfl|rfl <;> simp
  let b := fun u : ℝ => exp (-((u:ℂ)^2))
  have cb : ContDiff ℝ ∞ b := (ofRealCLM.contDiff.pow 2).neg.cexp
  have nb (u : ℝ) : ‖b u‖ = Real.exp (-(u^2)) := by
    rw [norm_exp]; congr 1; norm_cast
  obtain ⟨H, cH, eH⟩ := quotient (F := fun u => G u - G 0 * b u)
    (hG.sub (contDiff_const.mul cb)) (by simp [b])
  let H' := deriv H
  have cH' : Continuous H' := (contDiff_infty_iff_deriv.mp cH).2.continuous
  have dH (u : ℝ) : HasDerivAt H (H' u) u := ((cH.differentiable (by simp)) u).hasDerivAt
  let R := max M 1
  have far (u : ℝ) (hu : R < |u|) : H u = -(G 0) * (b u / u) := by
    have hu0 : (u:ℂ) ≠ 0 := by
      rw [ofReal_ne_zero, ← abs_pos]; exact (zero_lt_one.trans_le (le_max_right M 1)).trans hu
    have e := eH u
    rw [h0 u ((le_max_left M 1).trans_lt hu), real_smul] at e
    field_simp
    linear_combination -e
  have large (u : ℝ) (hu : R < |u|) : 1 ≤ |u| := ((le_max_right M 1).trans_lt hu).le
  have iH : Integrable H := by
    apply decay cH.continuous (C := ‖G 0‖) (R := R)
    intro u hu
    rw [far u hu, norm_mul, norm_neg, norm_div, nb, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_nonneg _) (large u hu)) (norm_nonneg _)
  have iH' : Integrable H' := by
    apply decay cH' (C := ‖G 0‖*3) (R := R)
    intro u hu
    have hu0 : (u:ℂ) ≠ 0 := by
      rw [ofReal_ne_zero, ← abs_pos]; exact zero_lt_one.trans_le (large u hu)
    have near : H =ᶠ[𝓝 u] fun u => -(G 0) * (b u / u) :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_abs).mem_nhds hu)
        fun v hv => far v hv
    have d1 : HasDerivAt b (b u * (-(2*u))) u := by
      have h := (((hasDerivAt_id' u).ofReal_comp.pow 2).neg).cexp
      simpa using h
    have d := ((d1.div (hasDerivAt_id' u).ofReal_comp hu0).const_mul (-(G 0))).congr_of_eventuallyEq near
    have e : H' u = -(G 0) * (b u * (-2 - 1/(u:ℂ)^2)) := by
      rw [show H' u = _ from d.deriv]
      push_cast
      field_simp
    rw [e, norm_mul, norm_neg, norm_mul, nb, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    have : ‖1/(u:ℂ)^2‖ ≤ 1 := by
      rw [norm_div, norm_one, norm_pow, norm_real, Real.norm_eq_abs]
      exact div_le_one_of_le₀ (one_le_pow₀ (large u hu)) (by positivity)
    norm_num at this ⊢
    linarith
  have unit (l u : ℝ) : ‖exp (ε*I*l*u^2)‖ = 1 := by
    rw [show (ε:ℂ)*I*l*u^2 = ((ε*l*u^2 : ℝ):ℂ)*I by push_cast; ring, norm_exp_ofReal_mul_I]
  have osc (l : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
      Integrable (fun u : ℝ => f u * exp (ε*I*l*u^2)) :=
    hf.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun u => (unit l u).le)
  have iG : Integrable G := by
    apply decay hG.continuous (C := 0) (R := M)
    intro u hu
    simp [h0 u hu]
  have ib : Integrable b := decay cb.continuous (C := 1) (R := 0) fun u _ => by rw [nb, one_mul]
  have iuH : Integrable (fun u : ℝ => (u:ℂ) * H u) := by
    refine (iG.sub (ib.const_mul (G 0))).congr (Eventually.of_forall fun u => ?_)
    simpa using eH u
  have parts (l : ℝ) (hl : 0 < l) : (∫ u : ℝ, (u:ℂ) * H u * exp (ε*I*l*u^2)) =
      -(1/(2*(ε*I)*l)) * ∫ u, H' u * exp (ε*I*l*u^2) := by
    have hc : (l:ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    have dv (u : ℝ) : HasDerivAt (fun u : ℝ => 1/(2*(ε*I)*l) * exp (ε*I*l*u^2))
        (u * exp (ε*I*l*u^2)) u := by
      have h := ((((hasDerivAt_id' u).ofReal_comp.pow 2).const_mul (ε*I*l)).cexp).const_mul
        (1/(2*(ε*I)*l))
      convert h using 1
      simp only [Pi.pow_apply]
      have hc' := (mul_ne_zero_iff.mp eI).1
      push_cast
      field_simp
    have k := integral_mul_deriv_eq_deriv_mul_of_integrable (u := H) (u' := H')
      (fun u _ => dH u) (fun u _ => dv u)
      ((osc l iuH).congr (Eventually.of_forall fun u => by simp; ring))
      (((osc l iH').const_mul (1/(2*(ε*I)*l))).congr (Eventually.of_forall fun u => by simp; ring))
      (((osc l iH).const_mul (1/(2*(ε*I)*l))).congr (Eventually.of_forall fun u => by simp; ring))
    rw [← integral_const_mul]
    calc _ = ∫ u, H u * (u * exp (ε*I*l*u^2)) := by congr 1; funext u; ring
      _ = _ := k
      _ = _ := by rw [← integral_neg]; congr 1; funext u; ring
  have small : (fun l : ℝ => ∫ u : ℝ, (u:ℂ) * H u * exp (ε*I*l*u^2)) =O[atTop] (fun l => 1/l) := by
    apply IsBigO.of_bound (∫ u, ‖H' u‖)
    filter_upwards [eventually_gt_atTop 0] with l hl
    have ne : ‖(ε:ℂ)*I‖ = 1 := by rcases he with rfl|rfl <;> simp
    have k : ‖∫ u, H' u * exp (ε*I*l*u^2)‖ ≤ ∫ u, ‖H' u‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; funext u
      rw [norm_mul, unit, mul_one]
    rw [parts l hl, norm_mul, norm_neg, norm_div, norm_one, norm_mul, norm_mul, ne, norm_real,
      Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by positivity : 0 ≤ 1/l), mul_comm]
    apply mul_le_mul k _ (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    apply one_div_le_one_div_of_le hl
    norm_num
    linarith
  have main := ((root he).const_mul_left (G 0)).add small
  refine main.congr_left fun l => ?_
  have first : (∫ u : ℝ, G 0 * (b u * exp (ε*I*l*u^2))) =
      G 0 * ((π:ℂ) / (1 - ε*I*l)) ^ (1/2 : ℂ) := by
    rw [integral_const_mul, ← complexGaussian (by simp)]
    unfold gaussian
    congr 2; funext u
    rw [← exp_add]; congr 1; ring
  have sum : (∫ u : ℝ, G u * exp (ε*I*l*u^2)) =
      (∫ u : ℝ, G 0 * (b u * exp (ε*I*l*u^2))) + ∫ u : ℝ, (u:ℂ) * H u * exp (ε*I*l*u^2) := by
    rw [← integral_add ((osc l ib).const_mul (G 0)) (osc l iuH)]
    congr 1; funext u
    have e := eH u
    rw [real_smul] at e
    linear_combination exp (ε*I*l*u^2) * e
  rw [sum, first]
  ring

end
end Arche.Lessons.Asymptotics.SquarePhase

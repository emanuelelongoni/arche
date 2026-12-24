import Mathlib

open MeasureTheory Real Set
noncomputable section
namespace Arche.Lessons.LimitTheorems.FalseMoments

def density (e x : ℝ) :=
  1 / (x * √(2 * π)) * exp (-(log x)^2 / 2) * (1 + e * sin (2 * π * log x))

def bell (u : ℝ) := exp (-(1/2 : ℝ) * u^2)
def wave (u : ℝ) := bell u * sin (2 * π * u)

lemma oddIntegral : (∫ u, wave u) = 0 := by
  have h : (fun u => wave (-u)) = fun u => -wave u := by
    funext u
    simp [wave, bell]
  have e := integral_neg_eq_self (μ := volume) wave
  rw [h, integral_neg] at e
  linarith

lemma gaussian (e : ℝ) :
    Integrable (fun u => bell u + e * wave u) ∧
    (∫ u, bell u + e * wave u) = √(2 * π) := by
  have hb : Integrable bell := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
  have hw : Integrable wave := by
    apply hb.mono' (by unfold wave bell; fun_prop)
    filter_upwards with u
    rw [Real.norm_eq_abs, wave, abs_mul, abs_of_pos (show 0 < bell u from exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)
  refine ⟨hb.add (hw.const_mul e), ?_⟩
  rw [integral_add hb (hw.const_mul e), integral_const_mul, oddIntegral, mul_zero, add_zero]
  unfold bell
  rw [integral_gaussian, show π / (1/2) = 2 * π by ring]

lemma shift (e : ℝ) (k : ℕ) (u : ℝ) :
    exp (u+k) • (exp (u+k)^k * density e (exp (u+k))) =
      exp ((k:ℝ)^2/2) / √(2 * π) * (bell u + e * wave u) := by
  unfold density wave bell
  rw [smul_eq_mul, log_exp, ← Real.exp_natCast_mul,
    show 2 * π * (u+k) = 2 * π * u + k * (2 * π) by ring, sin_add_nat_mul_two_pi]
  have h : exp ((k:ℝ)*(u+k)) * exp (-(u+k)^2/2) =
      exp ((k:ℝ)^2/2) * exp (-(1/2:ℝ)*u^2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have hn := exp_pos (u+k)
  have hp : 0 < √(2 * π) := by positivity
  field_simp
  ring_nf at h ⊢
  grind

lemma moment (e : ℝ) (k : ℕ) :
    IntegrableOn (fun x => x^k * density e x) (Ioi 0) ∧
    (∫ x in Ioi 0, x^k * density e x) = exp ((k:ℝ)^2/2) := by
  let g := fun x : ℝ => x^k * density e x
  let f := fun u : ℝ => exp u • g (exp u)
  have hs : (fun u => f (u+k)) = fun u =>
      exp ((k:ℝ)^2/2) / √(2 * π) * (bell u + e * wave u) := funext (shift e k)
  have hi : Integrable (fun u => f (u+k)) := by
    rw [hs]
    exact (gaussian e).1.const_mul _
  constructor
  · apply (integrable_comp_exp g).mp
    simpa [f] using hi.comp_add_right (-(k:ℝ))
  · rw [← integral_comp_exp g]
    change (∫ u, f u) = _
    rw [← integral_add_right_eq_self f (k:ℝ), hs, integral_const_mul, (gaussian e).2,
      div_mul_cancel₀ _ (by positivity)]

lemma cont (e : ℝ) : ContinuousOn (density e) (Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  unfold density
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

/-- prob.limits.false-moments.witness. Distinct densities modulo null sets with identical moments. -/
theorem witness :
    (∀ e : ℝ, |e| ≤ 1 →
      (∀ x : ℝ, 0 < x → 0 ≤ density e x) ∧
      (∫ x in Ioi 0, density e x) = 1 ∧
      ∀ k : ℕ, IntegrableOn (fun x => x^k * density e x) (Ioi 0) ∧
        (∫ x in Ioi 0, x^k * density e x) = exp ((k:ℝ)^2/2)) ∧
    ∀ e d, e ≠ d → ¬ density e =ᵐ[volume.restrict (Ioi 0)] density d := by
  constructor
  · intro e he
    refine ⟨?_, by simpa using (moment e 0).2, moment e⟩
    intro x hx
    have h : |e * sin (2 * π * log x)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (abs_sin_le_one _)
    unfold density
    exact mul_nonneg (by positivity) (by linarith [(abs_le.mp h).1])
  · intro e d h hd
    have he := Measure.eqOn_of_ae_eq hd (cont e) (cont d)
      (by rw [interior_Ioi]; exact subset_closure)
      (show exp (1/4) ∈ Ioi (0:ℝ) from exp_pos _)
    unfold density at he
    rw [log_exp, show 2 * π * (1/4) = π/2 by ring, sin_pi_div_two] at he
    apply h
    have hh := mul_left_cancel₀ (by positivity : 1 / (exp (1/4) * √(2 * π)) *
      exp (-(1/4)^2 / 2) ≠ 0) he
    linarith


open ProbabilityTheory

def law (e : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (density e x))

lemma md (e : ℝ) : Measurable (fun x => ENNReal.ofReal (density e x)) := by
  unfold density
  fun_prop

lemma positive {e : ℝ} (he : |e| ≤ 1) :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ density e x :=
  (ae_restrict_mem measurableSet_Ioi).mono (witness.1 e he).1

lemma prob {e : ℝ} (he : |e| ≤ 1) : IsProbabilityMeasure (law e) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal _ (positive he), (witness.1 e he).2.1,
    ENNReal.ofReal_one]
  simpa [IntegrableOn] using (moment e 0).1

lemma lawMoment {e : ℝ} (he : |e| ≤ 1) (k : ℕ) :
    Integrable (fun x => x^k) (law e) ∧ (∫ x, x^k ∂law e) = exp ((k:ℝ)^2/2) := by
  have eq : (fun x => (ENNReal.ofReal (density e x)).toReal • x^k) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => x^k * density e x) := by
    filter_upwards [positive he] with x hx
    rw [ENNReal.toReal_ofReal hx,smul_eq_mul,mul_comm]
  unfold law
  rw [integrable_withDensity_iff_integrable_smul' (md e) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (md e) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact ⟨(moment e k).1.integrable.congr eq.symm,(integral_congr_ae eq).trans (moment e k).2⟩

/-- prob.limits.false-moments.witness. All absolute moments exist while the cdfs differ. -/
theorem counterexample {e d : ℝ} (he : |e| ≤ 1) (hd : |d| ≤ 1) (hne : e ≠ d) :
    IsProbabilityMeasure (law e) ∧ IsProbabilityMeasure (law d) ∧
    (∀ k : ℕ, Integrable (fun x => x^k) (law e) ∧ Integrable (fun x => x^k) (law d) ∧
      (∫ x, x^k ∂law e) = ∫ x, x^k ∂law d) ∧ cdf (law e) ≠ cdf (law d) := by
  have pe := prob he
  have pd := prob hd
  refine ⟨pe,pd,fun k => ⟨(lawMoment he k).1,(lawMoment hd k).1,
    (lawMoment he k).2.trans (lawMoment hd k).2.symm⟩,fun h => witness.2 e d hne ?_⟩
  have eq := (withDensity_eq_iff_of_sigmaFinite (md e).aemeasurable (md d).aemeasurable).mp
    (Measure.eq_of_cdf (law e) (law d) h)
  filter_upwards [eq,positive he,positive hd] with x hx hl hr
  exact (ENNReal.ofReal_eq_ofReal_iff hl hr).mp hx

/-- prob.limits.false-moments.witness, bounded-interval qualification by polynomial approximation. -/
theorem bounded {a b : ℝ} (μ ν : Measure (Icc a b)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ k : ℕ, (∫ x, (x:ℝ)^k ∂μ) = ∫ x, (x:ℝ)^k ∂ν) :
    μ = ν := by
  have hi (ρ : Measure (Icc a b)) [IsProbabilityMeasure ρ] (p : Polynomial ℝ) :
      Integrable (fun x : Icc a b => p.eval (x:ℝ)) ρ :=
    (p.toContinuousMapOn (Icc a b)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (p : Polynomial ℝ) : (∫ x, p.eval (x:ℝ) ∂μ) = ∫ x, p.eval (x:ℝ) ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add,integral_add (hi μ p) (hi μ q),
        integral_add (hi ν p) (hi ν q),hp,hq]
    | monomial n c => simp [Polynomial.eval_monomial,integral_const_mul,h]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨p,hp'⟩ := exists_polynomial_near_continuousMap a b f.toContinuousMap (ε/2) (by linarith)
  have near (ρ : Measure (Icc a b)) [IsProbabilityMeasure ρ] :
      dist (∫ x, p.eval (x:ℝ) ∂ρ) (∫ x, f x ∂ρ) ≤ ε/2 := by
    rw [dist_eq_norm, ← integral_sub (hi ρ p) (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    apply (norm_integral_le_integral_norm _).trans
    have le := integral_mono ((hi ρ p).sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).norm
      (integrable_const (ε/2)) (fun x =>
        ((p.toContinuousMapOn (Icc a b) - f.toContinuousMap).norm_coe_le_norm x).trans hp'.le)
    simpa using le
  have lm := near μ
  rw [hp,dist_comm] at lm
  exact (dist_triangle _ _ _).trans ((add_le_add lm (near ν)).trans (by linarith))

end Arche.Lessons.LimitTheorems.FalseMoments
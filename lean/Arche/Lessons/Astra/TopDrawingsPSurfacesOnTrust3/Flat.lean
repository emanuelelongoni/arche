import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Shared

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Flat

open Filter Polynomial Real
open scoped Topology ContDiff
noncomputable section

/-- Every inverse monomial is a nonnegative power of x times an inverse
monomial in x². Thus the flat cutoff estimate applies on both sides. -/
lemma decay (p : ℝ[X]) :
    Tendsto (fun x : ℝ => p.eval x⁻¹ * expNegInvGlue (x^2)) (𝓝 0) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [add_mul] using hp.add hq
  | monomial n a =>
    have hs : Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 0) := by simpa using
      ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).pow 2)
    have h := ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).pow n).mul
      ((expNegInvGlue.tendsto_polynomial_inv_mul_zero (monomial n a)).comp hs)
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    simp only [Function.comp_apply,id_eq,eval_monomial, inv_pow]
    by_cases hx : x = 0
    · simp [hx]
    rw [pow_right_comm x 2 n]
    field_simp

def term (p q : ℝ[X]) (x : ℝ) :=
  (p.eval x⁻¹ * sin x⁻¹ + q.eval x⁻¹ * cos x⁻¹) * expNegInvGlue (x^2)

lemma bounded (p : ℝ[X]) (u : ℝ → ℝ) (hu : ∀ t, |u t| ≤ 1) :
    Tendsto (fun x : ℝ => p.eval x⁻¹ * u x⁻¹ * expNegInvGlue (x^2)) (𝓝 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp (decay p))
  rw [mul_right_comm, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hu _)

lemma ratio_term (p q : ℝ[X]) :
    Tendsto (fun x : ℝ => term p q x / x) (𝓝 0) (𝓝 0) := by
  have h := (bounded (p*X) sin abs_sin_le_one).add (bounded (q*X) cos abs_cos_le_one)
  rw [add_zero] at h
  refine h.congr fun x => ?_
  simp only [term,eval_mul,eval_X,div_eq_mul_inv]
  ring

def nextP (p q : ℝ[X]) := X^2 * (2 * X * p - p.derivative + q)
def nextQ (p q : ℝ[X]) := X^2 * (2 * X * q - q.derivative - p)

lemma cutoff {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun t : ℝ => expNegInvGlue (t^2))
    (2 * (x⁻¹)^3 * expNegInvGlue (x^2)) x := by
  have h := (((hasDerivAt_id' x).pow 2).fun_inv (by simpa using hx)).neg.exp
  apply HasDerivAt.congr_of_eventuallyEq (f := fun y : ℝ => exp (-(y^2)⁻¹))
  · rw [show expNegInvGlue (x^2) = exp (-(x^2)⁻¹) by
      simp [expNegInvGlue,not_le.mpr (sq_pos_of_ne_zero hx)]]
    convert h using 1
    simp [Pi.pow_apply]
    field_simp
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  simp [expNegInvGlue,not_le.mpr (sq_pos_of_ne_zero hy)]

lemma step (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (term p q) (term (nextP p q) (nextQ p q) x) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have z (a b : ℝ[X]) : term a b 0 = 0 := by simp [term]
    simpa only [z,zero_add,sub_zero,smul_eq_mul,← div_eq_inv_mul] using
      (ratio_term p q).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have inv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x⁻¹)^2) x := by
    simpa only [inv_pow] using hasDerivAt_inv hx
  have h := ((((p.hasDerivAt x⁻¹).mul (hasDerivAt_sin x⁻¹)).add
    ((q.hasDerivAt x⁻¹).mul (hasDerivAt_cos x⁻¹))).comp x inv).mul (cutoff hx)
  convert h using 1
  · rfl
  · simp only [nextP,nextQ,term,eval_mul,eval_add,eval_sub,eval_X,eval_pow,eval_ofNat,
      Function.comp_apply,Pi.add_apply,Pi.mul_apply]
    ring

theorem formula (n : ℕ) : ∃ p q : ℝ[X], iteratedDeriv n Shared.wave = term p q := by
  induction n with
  | zero =>
    refine ⟨1,0,?_⟩
    rw [iteratedDeriv_zero]
    ext x
    by_cases hx : x = 0
    · simp [hx,Shared.wave,term]
    simp [Shared.wave,term,expNegInvGlue,not_le.mpr (sq_pos_of_ne_zero hx),
      neg_div,one_div,mul_comm]
  | succ n ih =>
    obtain ⟨p,q,e⟩ := ih
    rw [iteratedDeriv_succ,e]
    exact ⟨_,_,funext fun x => (step p q x).deriv⟩

theorem ratio (n : ℕ) :
    Tendsto (fun x : ℝ => iteratedDeriv n Shared.wave x / x) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨p,q,e⟩ := formula n
  rw [e]
  exact (ratio_term p q).mono_left nhdsWithin_le_nhds

theorem flat (n : ℕ) : iteratedDeriv n Shared.wave 0 = 0 := by
  obtain ⟨p,q,e⟩ := formula n
  simp [e,term]

theorem smooth : ContDiff ℝ ∞ Shared.wave := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  obtain ⟨p,q,e⟩ := formula n
  rw [e]
  exact fun x => (step p q x).differentiableAt

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.Flat

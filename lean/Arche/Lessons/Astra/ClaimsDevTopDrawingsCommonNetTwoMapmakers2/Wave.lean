import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Wave

open Real Filter Set Polynomial
open scoped ContDiff Topology
noncomputable section

private def term (p : ℝ[X]) (a x : ℝ) :=
  p.eval (x^2)⁻¹ * expNegInvGlue (x^2) * sin (x⁻¹ + a)

private lemma tend (p : ℝ[X]) (a : ℝ) : Tendsto (term p a) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x^2) (𝓝 0) (𝓝 ((0:ℝ)^2)) from (continuousAt_id.pow 2).tendsto)
  have ht := (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).comp h
  apply squeeze_zero_norm _ ht.norm
  intro x
  simp only [term, Function.comp_apply, norm_mul]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

private def nextP (p : ℝ[X]) := X ^ 2 * (p - derivative p)

private lemma step (p : ℝ[X]) (a x : ℝ) :
    HasDerivAt (term p a)
      (2*x * term (nextP p) a x - term (p * X) (a + π/2) x) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope]
    simp only [term, zero_pow (by decide : 2 ≠ 0), expNegInvGlue.zero, mul_zero, zero_mul,
      sub_zero]
    have h := tendsto_id.mul (tend (p * X) a)
    rw [zero_mul] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    simp only [id_eq, term, slope_def_field, eval_mul, eval_X, zero_pow (by decide : 2 ≠ 0),
      expNegInvGlue.zero, mul_zero, zero_mul, sub_zero]
    field_simp
  · have hg := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p (x^2)).comp x
      (hasDerivAt_pow 2 x)
    have hs := ((hasDerivAt_inv hx).add_const a).sin
    convert (hg.mul hs) using 1 <;> try rfl
    simp [nextP, term, ← add_assoc, Real.sin_add_pi_div_two]
    ring

private lemma smoothTerm (p : ℝ[X]) (a : ℝ) : ContDiff ℝ ∞ (term p a) := by
  apply contDiff_all_iff_nat.2 (fun n => ?_) ⊤
  induction n generalizing p a with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (step p a x).continuousAt)
  | succ n ih =>
    rw [show ((n+1 : ℕ) : WithTop ℕ∞) = n+1 from rfl]
    refine contDiff_succ_iff_deriv.mpr ⟨fun x => (step p a x).differentiableAt, by simp, ?_⟩
    rw [funext (fun x => (step p a x).deriv)]
    exact ((contDiff_const.mul contDiff_id).mul (ih _ _)).sub (ih _ _)

private lemma flat (n : ℕ) (p : ℝ[X]) (a : ℝ) : iteratedDeriv n (term p a) 0 = 0 := by
  induction n using Nat.strong_induction_on generalizing p a with
  | ind n ih =>
    cases n with
    | zero => simp [term]
    | succ n =>
      have ht (q : ℝ[X]) (b : ℝ) : ContDiffAt ℝ n (term q b) 0 :=
        ((smoothTerm q b).of_le (by simp)).contDiffAt
      have hi : ContDiffAt ℝ n (fun x : ℝ => 2*x) 0 := by fun_prop
      rw [iteratedDeriv_succ', funext (fun x => (step p a x).deriv),
        iteratedDeriv_fun_sub (hi.mul (ht _ _)) (ht _ _), iteratedDeriv_fun_mul hi (ht _ _),
        ih n (by omega), sub_zero]
      exact Finset.sum_eq_zero fun i _ => by rw [ih (n-i) (by omega),mul_zero]

/-- Totalized division gives the specified value zero at the origin. -/
def wave (x : ℝ) := exp (-1 / x^2) * sin (1/x)

private lemma eq : wave = term 1 0 := by
  funext x
  by_cases hx : x = 0
  · simp [wave, term, hx]
  · simp [wave, term, expNegInvGlue, (sq_pos_of_ne_zero hx).not_ge, one_div, neg_div]

private lemma many : {x ∈ Icc (0:ℝ) 1 | wave x = 0}.Infinite := by
  let z (n : ℕ) := (((n+1 : ℕ) : ℝ) * π)⁻¹
  have inj : Function.Injective z := by
    intro m n h
    have e := mul_right_cancel₀ Real.pi_ne_zero (inv_injective h)
    exact Nat.succ.inj (Nat.cast_injective e)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  have lb : 1 ≤ ((n+1 : ℕ) : ℝ) * π :=
    one_le_mul_of_one_le_of_one_le (by simp) (by linarith [pi_gt_three])
  refine ⟨⟨by unfold z; positivity, inv_le_one_of_one_le₀ lb⟩, ?_⟩
  rw [wave, one_div, show (z n)⁻¹ = ((n+1 : ℕ) : ℝ) * π by simp [z],
    sin_nat_mul_pi, mul_zero]

private lemma no_interval (a b : ℝ) (h : a < b) : ∃ x ∈ Ioo a b, wave x ≠ 0 := by
  by_contra! he
  obtain ⟨y,hy,hy'⟩ := exists_between h
  obtain ⟨z,hz,hz'⟩ := exists_between hy'
  obtain ⟨x,hx,h0⟩ : ∃ x ∈ Ioo a b, x ≠ 0 := by
    by_cases e : y = 0
    · exact ⟨z,⟨hy.trans hz,hz'⟩, (e ▸ hz : 0 < z).ne'⟩
    exact ⟨y,⟨hy,hy'⟩,e⟩
  have near : (fun t : ℝ => sin t⁻¹) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    simpa [wave, one_div, Real.exp_ne_zero] using he t ht
  have hc := (hasDerivAt_inv h0).sin.unique
    ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq near)
  have hc' : cos x⁻¹ = 0 :=
    (mul_eq_zero.mp hc).resolve_right (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 h0)))
  have hs : sin x⁻¹ = 0 := near.eq_of_nhds
  have hsc := Real.sin_sq_add_cos_sq x⁻¹
  rw [hc', hs] at hsc
  norm_num at hsc

theorem certificate :
    wave 0 = 0 ∧ ContDiff ℝ ∞ wave ∧ (∀ n, iteratedDeriv n wave 0 = 0) ∧
    {x ∈ Icc (0:ℝ) 1 | wave x = 0}.Infinite ∧
    (∀ a b : ℝ, a < b → ∃ x ∈ Ioo a b, wave x ≠ 0) ∧
    ¬ (wave =ᶠ[𝓝 0] fun _ => 0) := by
  refine ⟨by simp [wave], eq.symm ▸ smoothTerm 1 0, fun n => by rw [eq,flat],
    many, no_interval, ?_⟩
  intro h
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨x,hx,hne⟩ := no_interval a b (ha.trans hb)
  exact hne (hs hx)

end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Wave

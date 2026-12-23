import Mathlib
open Set Filter Topology Real
namespace Arche.Lessons.Derivatives.Flat
open Polynomial
noncomputable def flat (x : ℝ) := if x = 0 then 0 else exp (-(1/x^2))

private lemma powers (m : ℕ) :
    Tendsto (fun x => flat x / x^m) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  let M := (m:ℝ)+1
  have pm : 0 < M := by unfold M; positivity
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have lim : Tendsto (fun x : ℝ => M^(m+1)*|x|^(m+2)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0)).abs.pow (m+2)).const_mul (M^(m+1)))
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have nz : x ≠ 0 := hx
  let t := 1/x^2
  have pt : 0 < t := by unfold t; positivity
  have tangent : t/M ≤ exp (t/M) := by linarith [add_one_le_exp (t/M)]
  have bound := pow_le_pow_left₀ (div_pos pt pm).le tangent (m+1)
  rw [← exp_natCast_mul,show ↑(m+1 : ℕ)*(t/M) = t by
    rw [Nat.cast_add,Nat.cast_one]; change M*(t/M) = t; field_simp] at bound
  rw [Real.norm_eq_abs,abs_div,abs_pow,show flat x = exp (-(1/x^2)) by simp [flat,nz],exp_neg,abs_of_pos (by positivity)]
  have px := abs_pos.mpr nz
  calc
    _ ≤ ( (t/M)^(m+1) )⁻¹ / |x|^m :=
      div_le_div_of_nonneg_right ((inv_anti₀ (by positivity) bound)) (by positivity)
    _ = _ := by
      unfold t
      rw [← sq_abs x,← inv_pow,inv_div,one_div,div_inv_eq_mul,mul_pow,← pow_mul]
      rw [show 2*(m+1) = m+2+m by omega,pow_add _ (m+2) m]
      field_simp

private lemma quotient (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => p.eval x⁻¹ * flat x / x) (𝓝[≠] 0) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [add_mul,add_div] using hp.add hq
  | monomial n a =>
    have h := (powers (n+1)).const_mul a
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have nz : x ≠ 0 := hx
    rw [eval_monomial,inv_pow,pow_succ]
    field_simp

private lemma away {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt flat (2/x^3 * flat x) x := by
  have h := (((hasDerivAt_id' x).pow 2).fun_inv (by simpa using hx)).neg.exp
  apply HasDerivAt.congr_of_eventuallyEq (f := fun y : ℝ => exp (-(y^2)⁻¹))
  · rw [show flat x = exp (-(1/x^2)) by simp [flat,hx],one_div]
    convert h using 1
    simp [Pi.pow_apply]
    field_simp
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  simp [flat,hy,one_div]

noncomputable def nextPoly (p : Polynomial ℝ) :=
  -p.derivative * X^2 + p * (2 * X^3)

private lemma step (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => p.eval y⁻¹ * flat y)
      ((nextPoly p).eval x⁻¹ * flat x) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa only [show flat 0 = 0 by simp [flat],mul_zero,zero_add,sub_zero,smul_eq_mul,← div_eq_inv_mul] using quotient p
  have prod := ((p.hasDerivAt x⁻¹).comp x ((hasDerivAt_id' x).fun_inv hx)).mul (away hx)
  convert prod using 1 <;> try rfl
  simp [nextPoly]
  field_simp

private lemma derivatives (n : ℕ) : ∃ p : Polynomial ℝ,
    iteratedDeriv n flat = (fun x => p.eval x⁻¹ * flat x) ∧
    Differentiable ℝ (iteratedDeriv n flat) := by
  have form : ∃ p : Polynomial ℝ, iteratedDeriv n flat = (fun x => p.eval x⁻¹ * flat x) := by
    induction n with
    | zero => exact ⟨1,by ext; simp⟩
    | succ k ih =>
      obtain ⟨p,hp⟩ := ih
      rw [iteratedDeriv_succ,hp]
      exact ⟨nextPoly p,funext fun x => (step p x).deriv⟩
  obtain ⟨p,hp⟩ := form
  exact ⟨p,hp,hp.symm ▸ (show Differentiable ℝ (fun x : ℝ => p.eval x⁻¹ * flat x)
    from fun x => (step p x).differentiableAt)⟩

/-- ana.deriv.false-taylor.witness -/
theorem witness :
    (∀ n, Differentiable ℝ (iteratedDeriv n flat) ∧ iteratedDeriv n flat 0 = 0) ∧
    (∀ x : ℝ, HasSum (fun n => iteratedDeriv n flat 0 / (n.factorial : ℝ) * x^n) 0) ∧
    (∀ x, x ≠ 0 → 0 < flat x) ∧
    ¬ ∀ᶠ x in 𝓝 (0:ℝ), HasSum (fun n => iteratedDeriv n flat 0 / (n.factorial : ℝ) * x^n) (flat x) := by
  have zero (n : ℕ) : Differentiable ℝ (iteratedDeriv n flat) ∧ iteratedDeriv n flat 0 = 0 := by
    obtain ⟨p,hp,hd⟩ := derivatives n
    exact ⟨hd,by simp [hp,flat]⟩
  have series (x : ℝ) : HasSum (fun n => iteratedDeriv n flat 0 / (n.factorial : ℝ) * x^n) 0 := by
    simp [fun n => (zero n).2]
  have pos (x : ℝ) (hx : x ≠ 0) : 0 < flat x := by simp [flat,hx,exp_pos]
  refine ⟨zero,series,pos,?_⟩
  intro h
  obtain ⟨x,hx,he⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact (pos x (ne_of_gt hx)).ne (HasSum.unique (series x) he)


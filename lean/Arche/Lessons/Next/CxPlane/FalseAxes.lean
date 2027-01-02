import Arche.Lessons.ComplexAnalysis.CauchyRiemann
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

/-!
Certificate for `ana.plane.false-axes.witness`.

The partial derivatives of the real and the imaginary part at `0` are the derivatives of the
functions `x ↦ Re f(x)`, `y ↦ Re f(iy)`, `x ↦ Im f(x)`, `y ↦ Im f(iy)` of one real variable at `0`.
-/

namespace Arche.Lessons.Next.CxPlane.FalseAxes

open Complex Filter
open scoped Topology

/-- At `0` the function `f` has the partial derivatives `ux`, `uy` of the real part and `vx`, `vy`
of the imaginary part. -/
def Partials (f : ℂ → ℂ) (ux uy vx vy : ℝ) : Prop :=
  HasDerivAt (fun x : ℝ => (f x).re) ux 0 ∧ HasDerivAt (fun y : ℝ => (f (y * I)).re) uy 0 ∧
  HasDerivAt (fun x : ℝ => (f x).im) vx 0 ∧ HasDerivAt (fun y : ℝ => (f (y * I)).im) vy 0

/-- `ana.plane.false-axes`, the refuted claim. -/
def Claim : Prop :=
  ∀ f : ℂ → ℂ, Continuous f → ∀ ux uy vx vy : ℝ, Partials f ux uy vx vy →
    ux = vy → uy = -vx → DifferentiableAt ℂ f 0

/-- The function of the witness. -/
noncomputable def f (z : ℂ) : ℂ := if z = 0 then 0 else z ^ 5 / (‖z‖ : ℂ) ^ 4

theorem f_zero : f 0 = 0 := ite_eq_left rfl

theorem f_of_ne {z : ℂ} (h : z ≠ 0) : f z = z ^ 5 / (‖z‖ : ℂ) ^ 4 := ite_eq_right h

/-- The function keeps the absolute value. -/
theorem norm_f (z : ℂ) : ‖f z‖ = ‖z‖ := by
  by_cases h : z = 0
  · rw [h, f_zero]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [f_of_ne h, norm_div, norm_pow, norm_pow, norm_real, norm_norm]
  field_simp

/-- At `0` by the absolute value, elsewhere as a quotient. -/
theorem continuous_f : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases h : z = 0
  · subst h
    rw [ContinuousAt, f_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_f]
    exact tendsto_norm_zero
  · have c₁ : ContinuousAt (fun z : ℂ => z ^ 5) z := (continuous_pow 5).continuousAt
    have c₂ : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ) ^ 4) z :=
      ((continuous_ofReal.comp continuous_norm).pow 4).continuousAt
    have hn : (‖z‖ : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))
    have hc : ContinuousAt (fun z : ℂ => z ^ 5 / (‖z‖ : ℂ) ^ 4) z := c₁.div₀ c₂ hn
    refine hc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with w hw using (f_of_ne hw).symm

/-- On the first axis the function is the identity. -/
theorem f_real (x : ℝ) : f x = x := by
  by_cases h : x = 0
  · rw [h, ofReal_zero, f_zero]
  have hx : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  have e : (‖(x : ℂ)‖ : ℂ) ^ 4 = (x : ℂ) ^ 4 := by
    rw [norm_real, Real.norm_eq_abs, ← ofReal_pow, ← ofReal_pow, Even.pow_abs (by decide)]
  rw [f_of_ne hx, e]
  field_simp

/-- On the second axis the function is the identity. -/
theorem f_imag (y : ℝ) : f (y * I) = y * I := by
  by_cases h : y = 0
  · rw [h, ofReal_zero, zero_mul, f_zero]
  have hy : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  have e : (‖(y : ℂ) * I‖ : ℂ) ^ 4 = (y : ℂ) ^ 4 := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, ← ofReal_pow, ← ofReal_pow,
      Even.pow_abs (by decide)]
  rw [f_of_ne (mul_ne_zero hy I_ne_zero), e, div_eq_iff (pow_ne_zero _ hy)]
  linear_combination (y : ℂ) ^ 5 * I * (I ^ 2 - 1) * I_sq

/-- The partial derivatives at `0` are those of the identity. -/
theorem partials_f : Partials f 1 0 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [f_real] using hasDerivAt_id' (0 : ℝ)
  · simpa [f_imag] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [f_real] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [f_imag] using hasDerivAt_id' (0 : ℝ)

/-- In the direction `θ` the difference quotient is `e^{4iθ}`, whatever `r` is. -/
theorem quotient_f {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (f (r * exp (θ * I)) - f 0) / (r * exp (θ * I)) = exp (4 * I * θ) := by
  have h₀ : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hn : ‖(r : ℂ) * exp (θ * I)‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have e : exp (4 * I * θ) = exp (θ * I) ^ 4 := by
    rw [← exp_natCast_mul]
    push_cast
    ring_nf
  have hx := exp_ne_zero (θ * I)
  rw [f_zero, sub_zero, f_of_ne (mul_ne_zero h₀ hx), hn, e]
  field_simp

/-- On the diagonal the quotient is `-1`. -/
theorem diagonal : exp (4 * I * ((Real.pi / 4 : ℝ) : ℂ)) = -1 := by
  rw [← exp_pi_mul_I]
  push_cast
  ring_nf

/-- The two directions exclude a limit of the difference quotient. -/
theorem no_limit : ¬∃ l : ℂ, Tendsto (fun h => (f h - f 0) / h) (𝓝[≠] 0) (𝓝 l) := by
  rintro ⟨l, hl⟩
  have key : ∀ θ : ℝ, exp (4 * I * θ) = l := by
    intro θ
    have t : Tendsto (fun r : ℝ => (r : ℂ) * exp (θ * I)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have c : Continuous fun r : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
        have := c.tendsto 0
        rw [ofReal_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt hr)) (exp_ne_zero _)
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hl.comp t)
    filter_upwards [self_mem_nhdsWithin] with r hr using (quotient_f hr θ).symm
  have h₀ := key 0
  have h₁ := key (Real.pi / 4)
  rw [diagonal] at h₁
  rw [ofReal_zero, mul_zero, exp_zero, ← h₁] at h₀
  norm_num at h₀

/-- So there is no complex derivative. -/
theorem not_differentiable : ¬DifferentiableAt ℂ f 0 := by
  intro h
  refine no_limit ⟨deriv f 0, ?_⟩
  have := h.hasDerivAt.tendsto_slope
  refine this.congr fun z => ?_
  rw [slope_def_field, sub_zero]

/-- What is true: for a map that is differentiable as a map of the real plane, the two equations
at the point are enough. -/
theorem enough {g : ℂ → ℂ} (hg : DifferentiableAt ℝ g 0) {ux uy vx vy : ℝ}
    (hp : Partials g ux uy vx vy) (h₁ : ux = vy) (h₂ : uy = -vx) : DifferentiableAt ℂ g 0 := by
  have dx : HasDerivAt (fun x : ℝ => g x) (fderiv ℝ g 0 1) 0 := by
    have e : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 0 := (hasDerivAt_id' (0 : ℂ)).comp_ofReal
    exact hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 e ofReal_zero.symm
  have dy : HasDerivAt (fun y : ℝ => g (y * I)) (fderiv ℝ g 0 I) 0 := by
    have e : HasDerivAt (fun y : ℝ => (y : ℂ) * I) I 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const I).comp_ofReal
    exact hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 e (by rw [ofReal_zero, zero_mul])
  obtain ⟨p₁, p₂, p₃, p₄⟩ := hp
  have q₁ := p₁.unique (reCLM.hasFDerivAt.comp_hasDerivAt 0 dx)
  have q₂ := p₂.unique (reCLM.hasFDerivAt.comp_hasDerivAt 0 dy)
  have q₃ := p₃.unique (imCLM.hasFDerivAt.comp_hasDerivAt 0 dx)
  have q₄ := p₄.unique (imCLM.hasFDerivAt.comp_hasDerivAt 0 dy)
  simp only [reCLM_apply, imCLM_apply] at q₁ q₂ q₃ q₄
  refine ((ComplexAnalysis.CauchyRiemann.cauchyRiemann g 0).1).2 ⟨hg, ?_, ?_⟩
  · rw [← q₁, ← q₄, h₁]
  · rw [← q₂, ← q₃, h₂]

/-- `ana.plane.false-axes.witness`: the function `z⁵ / |z|⁴` refutes the claim. -/
theorem falseAxes :
    -- the function
    Continuous f ∧ (∀ z, ‖f z‖ = ‖z‖) ∧
    -- on the axes
    (∀ x : ℝ, f x = x) ∧ (∀ y : ℝ, f (y * I) = y * I) ∧ Partials f 1 0 0 1 ∧
    -- in between
    (∀ r : ℝ, 0 < r → ∀ θ : ℝ,
      (f (r * exp (θ * I)) - f 0) / (r * exp (θ * I)) = exp (4 * I * θ)) ∧
    exp (4 * I * ((Real.pi / 4 : ℝ) : ℂ)) = -1 ∧
    (¬∃ l : ℂ, Tendsto (fun h => (f h - f 0) / h) (𝓝[≠] 0) (𝓝 l)) ∧
    -- what is true, and that its assumption fails here
    (∀ g : ℂ → ℂ, DifferentiableAt ℝ g 0 → ∀ ux uy vx vy : ℝ, Partials g ux uy vx vy →
      ux = vy → uy = -vx → DifferentiableAt ℂ g 0) ∧
    ¬DifferentiableAt ℝ f 0 ∧
    -- the claim is false
    ¬Claim :=
  ⟨continuous_f, norm_f, f_real, f_imag, partials_f, fun _ hr θ => quotient_f hr θ, diagonal,
    no_limit, fun _ hg _ _ _ _ hp h₁ h₂ => enough hg hp h₁ h₂,
    fun h => not_differentiable (enough h partials_f rfl neg_zero.symm),
    fun h => not_differentiable (h f continuous_f 1 0 0 1 partials_f rfl neg_zero.symm)⟩

end Arche.Lessons.Next.CxPlane.FalseAxes

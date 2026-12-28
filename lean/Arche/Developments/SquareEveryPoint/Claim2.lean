import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.ana.complex.cauchy-riemann.square-every-point`, stated in the
question "Has f(z) = z-bar a complex derivative?" and in the part "If a formula is written with z and
z-bar".

The page's argument: near `z` a step `h` becomes nearly `ah + b·conj h`, and there is a complex
derivative exactly if `b = 0`. `parts a b` is the map `h ↦ ah + b·conj h`.
-/

namespace Arche.Developments.SquareEveryPoint.Claim2

open Complex ComplexConjugate

/-- The map `h ↦ ah + b·conj h`, linear over the real numbers. -/
noncomputable def parts (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • (1 : ℂ →L[ℝ] ℂ) + b • (conjCLE : ℂ →L[ℝ] ℂ)

@[simp] theorem parts_apply (a b h : ℂ) : parts a b h = a * h + b * conj h := by
  simp [parts]

/-- Two maps that are linear over the real numbers are equal if they agree at `1` and at `i`. -/
theorem ext_one_I {A B : ℂ →L[ℝ] ℂ} (h₁ : A 1 = B 1) (h₂ : A I = B I) : A = B :=
  ContinuousLinearMap.coe_injective (Complex.basisOneI.ext fun i => by fin_cases i <;> simpa)

/-- If the derivative in the plane is `h ↦ ah + b·conj h`, there is a complex derivative exactly if
`b = 0`, and then it is `a`. -/
theorem second_arrow {f : ℂ → ℂ} {z a b : ℂ} (h : HasFDerivAt f (parts a b) z) :
    (DifferentiableAt ℂ f z ↔ b = 0) ∧ (b = 0 → HasDerivAt f a z) := by
  have key : b = 0 → HasDerivAt f a z := by
    rintro rfl
    refine hasFDerivAt_of_restrictScalars ℝ h ?_
    ext w
    simp [mul_comm]
  refine ⟨⟨fun hd => ?_, fun hb => (key hb).differentiableAt⟩, key⟩
  have e := h.unique hd.hasDerivAt.complexToReal_fderiv
  have e₁ := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) e
  have e₂ := congrArg (fun L : ℂ →L[ℝ] ℂ => L I) e
  simp at e₁ e₂
  have e₃ : I * (2 * b) = 0 := by linear_combination I * e₁ - e₂
  simpa using e₃

/-- The step of the conjugate is the conjugate of the step. -/
theorem conj_step (z : ℂ) : HasFDerivAt (fun w : ℂ => conj w) (parts 0 1) z := by
  have e : (conjCLE : ℂ →L[ℝ] ℂ) = parts 0 1 := by apply ext_one_I <;> simp
  exact e ▸ (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt

/-- For `z² · conj z` the two numbers are `2z·conj z` and `z²`. -/
theorem sq_conj_step (z : ℂ) :
    HasFDerivAt (fun w : ℂ => w ^ 2 * conj w) (parts (2 * z * conj z) (z ^ 2)) z := by
  convert (hasDerivAt_pow 2 z).complexToReal_fderiv.fun_mul (conj_step z) using 1
  apply ext_one_I <;> simp <;> ring

/-- For `|z|²` the two numbers are `conj z` and `z`. -/
theorem norm_sq_step (z : ℂ) :
    HasFDerivAt (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ)) (parts (conj z) z) z := by
  have e : (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ)) = fun w => w * conj w := by
    funext w
    rw [mul_conj, normSq_eq_norm_sq]
  rw [e]
  convert (hasDerivAt_id' z).complexToReal_fderiv.fun_mul (conj_step z) using 1
  apply ext_one_I <;> simp <;> ring

/-- The claim `m2`. -/
theorem certificate :
    -- `conj z`: the difference quotient is `1` for real steps and `-1` for steps `it`; no derivative
    ((∀ (z : ℂ) (t : ℝ), t ≠ 0 → (conj (z + t) - conj z) / t = 1 ∧
        (conj (z + t * I) - conj z) / (t * I) = -1) ∧
      ∀ z : ℂ, ¬DifferentiableAt ℂ (fun w : ℂ => conj w) z) ∧
    -- `z² · conj z`: a derivative at `0` only, and there it is `0`
    ((∀ z : ℂ, DifferentiableAt ℂ (fun w : ℂ => w ^ 2 * conj w) z ↔ z = 0) ∧
      HasDerivAt (fun w : ℂ => w ^ 2 * conj w) 0 0) ∧
    -- `|z|²`: a derivative at `0` only, and there it is `0`
    ((∀ z : ℂ, DifferentiableAt ℂ (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ)) z ↔ z = 0) ∧
      HasDerivAt (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ)) 0 0) ∧
    -- the reason: the steps of the last two functions in the plane
    ∀ z : ℂ, HasFDerivAt (fun w : ℂ => w ^ 2 * conj w) (parts (2 * z * conj z) (z ^ 2)) z ∧
      HasFDerivAt (fun w : ℂ => ((‖w‖ ^ 2 : ℝ) : ℂ)) (parts (conj z) z) z := by
  refine ⟨⟨fun z t ht => ?_, fun z h => ?_⟩, ⟨fun z => ?_, ?_⟩, ⟨fun z => ?_, ?_⟩,
    fun z => ⟨sq_conj_step z, norm_sq_step z⟩⟩
  · have h : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
    have h' := I_ne_zero
    constructor
    · rw [map_add, conj_ofReal, add_sub_cancel_left, div_self h]
    · rw [map_add, map_mul, conj_ofReal, conj_I, add_sub_cancel_left, mul_neg, neg_div,
        div_self (mul_ne_zero h h')]
  · exact one_ne_zero ((second_arrow (conj_step z)).1.1 h)
  · rw [(second_arrow (sq_conj_step z)).1]
    exact pow_eq_zero_iff two_ne_zero
  · simpa using (second_arrow (sq_conj_step 0)).2 (by simp)
  · exact (second_arrow (norm_sq_step z)).1
  · simpa using (second_arrow (norm_sq_step 0)).2 rfl

end Arche.Developments.SquareEveryPoint.Claim2

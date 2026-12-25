import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.ana.linearise.symmetric.four-corners`, stated in the fourth part
of the problem "The diagonal knows everything", and for the margin note on functions of one
variable.
-/

namespace Arche.Developments.FourCorners.Claim8

open Filter Topology

/-- The sum over the four corners `a`, `a + h`, `a + k`, `a + h + k`, two with plus and two with
minus, for a function on the numbers. -/
def corners (f : ℝ → ℝ) (a h k : ℝ) : ℝ := f (a + h + k) - f (a + h) - f (a + k) + f a

/-- For a function `f` of one variable with the derivative `f'` near `a`, whose derivative `f'` has
the slope `c` at `a`: `Df` is differentiable at `a`, `f''(a) = c` and `D²f(a)(h, k) = c h k`. -/
theorem second {f f' : ℝ → ℝ} {a c : ℝ} (h1 : ∀ᶠ x in 𝓝 a, HasDerivAt f (f' x) x)
    (h2 : HasDerivAt f' c a) :
    DifferentiableAt ℝ (fderiv ℝ f) a ∧ deriv (deriv f) a = c ∧
      ∀ h k, fderiv ℝ (fderiv ℝ f) a h k = c * (h * k) := by
  have e : fderiv ℝ f =ᶠ[𝓝 a] fun x => f' x • ContinuousLinearMap.id ℝ ℝ := by
    filter_upwards [h1] with x hx
    rw [hx.hasFDerivAt.fderiv]
    ext
    simp
  have d := (h2.smul_const (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt.congr_of_eventuallyEq e
  refine ⟨d.differentiableAt, ?_, fun h k => ?_⟩
  · exact (h2.congr_of_eventuallyEq (h1.mono fun x hx => hx.deriv)).deriv
  · rw [d.fderiv]
    simp
    ring

/-- The claim `m8`. -/
theorem certificate (a h k : ℝ) :
    -- for `x²` the sum over the four corners and the second derivative are the same
    (corners (fun x => x ^ 2) a h k = 2 * h * k ∧
      DifferentiableAt ℝ (fderiv ℝ fun x : ℝ => x ^ 2) a ∧
      deriv (deriv fun x : ℝ => x ^ 2) a * (h * k) = 2 * h * k ∧
      fderiv ℝ (fderiv ℝ fun x : ℝ => x ^ 2) a h k = 2 * h * k) ∧
    -- for `x³` they differ by `3hk(h + k)`
    (corners (fun x => x ^ 3) a h k = 6 * a * h * k + 3 * h * k * (h + k) ∧
      DifferentiableAt ℝ (fderiv ℝ fun x : ℝ => x ^ 3) a ∧
      deriv (deriv fun x : ℝ => x ^ 3) a * (h * k) = 6 * a * h * k ∧
      fderiv ℝ (fderiv ℝ fun x : ℝ => x ^ 3) a h k = 6 * a * h * k) ∧
    -- the margin note: a function of one variable that is differentiable near `a`, and whose
    -- derivative is differentiable at `a`, has `D²f(a)(h, k) = f''(a) h k`
    (∀ f : ℝ → ℝ, (∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x) → DifferentiableAt ℝ (deriv f) a →
      DifferentiableAt ℝ (fderiv ℝ f) a ∧
      fderiv ℝ (fderiv ℝ f) a h k = deriv (deriv f) a * h * k) := by
  obtain ⟨d2, s2, b2⟩ := second (f := fun x => x ^ 2) (f' := fun x => 2 * x) (a := a) (c := 2)
    (.of_forall fun x => by simpa using hasDerivAt_pow 2 x)
    (by simpa using (hasDerivAt_id' a).const_mul 2)
  obtain ⟨d3, s3, b3⟩ := second (f := fun x => x ^ 3) (f' := fun x => 3 * x ^ 2) (a := a)
    (c := 3 * (2 * a)) (.of_forall fun x => by simpa using hasDerivAt_pow 3 x)
    (by simpa using (hasDerivAt_pow 2 a).const_mul 3)
  refine ⟨⟨?_, d2, ?_, ?_⟩, ⟨?_, d3, ?_, ?_⟩, fun f hf hd => ?_⟩
  · unfold corners
    ring
  · rw [s2]
    ring
  · rw [b2]
    ring
  · unfold corners
    ring
  · rw [s3]
    ring
  · rw [b3]
    ring
  · obtain ⟨d, -, b⟩ := second (hf.mono fun x hx => hx.hasDerivAt) hd.hasDerivAt
    exact ⟨d, by rw [b, mul_assoc]⟩

end Arche.Developments.FourCorners.Claim8

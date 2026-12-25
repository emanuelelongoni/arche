import Arche.Lessons.Derivatives.Rules

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.TwoCameras.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.deriv.mean-value.two-cameras`, stated in
the exercise "More than once".
-/

open Arche.Lessons.Derivatives.Rules (product)

/-- The slope of `(x² + 2mx + m(m-1))eˣ` has the same form, with `m + 1`. -/
theorem next (m x : ℝ) :
    HasDerivAt (fun t => (t ^ 2 + 2 * m * t + m * (m - 1)) * Real.exp t)
      ((x ^ 2 + 2 * (m + 1) * x + (m + 1) * (m + 1 - 1)) * Real.exp x) x := by
  have h := ((((hasDerivAt_pow 2 x).add ((hasDerivAt_id' x).const_mul (2 * m))).add_const
    (m * (m - 1))).mul (Real.hasDerivAt_exp x))
  refine h.congr_deriv ?_
  simp only [Pi.add_apply]
  push_cast
  ring

/-- The `m`-th slope of `x²eˣ`. -/
theorem slopes (m : ℕ) : iteratedDeriv m (fun x : ℝ => x ^ 2 * Real.exp x) =
    fun x : ℝ => (x ^ 2 + 2 * m * x + m * (m - 1)) * Real.exp x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [(next m x).deriv]
    push_cast
    ring

/-- The claim `m6`. `f1`, `f2`, `f3` are the first three slopes of `f`, and the same for `g`; `I` is
the interval on which the functions are given (or any other set of real numbers). -/
theorem certificate :
    -- the second slope of a product
    (∀ (I : Set ℝ) (f f1 f2 g g1 g2 : ℝ → ℝ),
      (∀ x ∈ I, HasDerivWithinAt f (f1 x) I x) → (∀ x ∈ I, HasDerivWithinAt f1 (f2 x) I x) →
      (∀ x ∈ I, HasDerivWithinAt g (g1 x) I x) → (∀ x ∈ I, HasDerivWithinAt g1 (g2 x) I x) →
      (∀ x ∈ I, HasDerivWithinAt (fun t => f t * g t) (f1 x * g x + f x * g1 x) I x) ∧
      (∀ x ∈ I, HasDerivWithinAt (fun t => f1 t * g t + f t * g1 t)
        (f2 x * g x + 2 * (f1 x * g1 x) + f x * g2 x) I x) ∧
      -- the third slope, if there are third slopes
      ∀ f3 g3 : ℝ → ℝ, (∀ x ∈ I, HasDerivWithinAt f2 (f3 x) I x) →
        (∀ x ∈ I, HasDerivWithinAt g2 (g3 x) I x) →
        ∀ x ∈ I, HasDerivWithinAt (fun t => f2 t * g t + 2 * (f1 t * g1 t) + f t * g2 t)
          (f3 x * g x + 3 * (f2 x * g1 x) + 3 * (f1 x * g2 x) + f x * g3 x) I x) ∧
    -- the hundredth slope of `x²eˣ`
    (∀ x : ℝ, iteratedDeriv 100 (fun t : ℝ => t ^ 2 * Real.exp t) x =
      (x ^ 2 + 200 * x + 9900) * Real.exp x) := by
  refine ⟨?_, fun x => ?_⟩
  · intro I f f1 f2 g g1 g2 hf hf1 hg hg1
    refine ⟨fun x hx => product (hf x hx) (hg x hx), fun x hx => ?_, ?_⟩
    · refine ((product (hf1 x hx) (hg x hx)).add
        (product (hf x hx) (hg1 x hx))).congr_deriv ?_
      ring
    · intro f3 g3 hf2 hg2 x hx
      refine (((product (hf2 x hx) (hg x hx)).add
        ((product (hf1 x hx) (hg1 x hx)).const_mul 2)).add
        (product (hf x hx) (hg2 x hx))).congr_deriv ?_
      ring
  · rw [slopes]
    norm_num

end Arche.Developments.TwoCameras.Claim6

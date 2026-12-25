import Arche.Lessons.Derivatives.Sign

set_option autoImplicit false

open Real

namespace Arche.Developments.UnderYourFeet.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.deriv.sign.under-your-feet`, stated in the problem
"Two laws".
-/

/-- A function on the line with the slope 0 everywhere is constant. -/
theorem flat {g : ℝ → ℝ} (h : ∀ x, HasDerivAt g 0 x) (x y : ℝ) : g x = g y :=
  (Arche.Lessons.Derivatives.Sign.sign (I := Set.univ) Set.ordConnected_univ
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => (h t).differentiableAt)).1
    (fun t _ => (h t).deriv) x trivial y trivial

/-- If `u' = v` and `v' = -u`, then `u² + v²` is constant. -/
theorem circle {u v : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (v x) x) (hv : ∀ x, HasDerivAt v (-u x) x)
    (x : ℝ) : u x ^ 2 + v x ^ 2 = u 0 ^ 2 + v 0 ^ 2 := by
  refine flat (g := fun x => u x ^ 2 + v x ^ 2) (fun x => ?_) x 0
  convert ((hu x).pow 2).add ((hv x).pow 2) using 1
  norm_num
  ring

/-- The claim `m10`. -/
theorem certificate :
    -- the solutions of the first law are exactly the functions `c e^(x²)`
    (∀ f : ℝ → ℝ, (∀ x, HasDerivAt f (2 * x * f x) x) ↔ ∃ c : ℝ, ∀ x, f x = c * exp (x ^ 2)) ∧
    -- every solution of the second law with the given start
    (∀ s c : ℝ → ℝ, (∀ x, HasDerivAt s (c x) x) → (∀ x, HasDerivAt c (-s x) x) →
      s 0 = 0 → c 0 = 1 → (∀ x, s x ^ 2 + c x ^ 2 = 1) ∧ s = sin ∧ c = cos) ∧
    -- and the sine and the cosine are one
    ((∀ x, HasDerivAt sin (cos x) x) ∧ (∀ x, HasDerivAt cos (-sin x) x) ∧ sin 0 = 0 ∧
      cos 0 = 1) := by
  refine ⟨fun f => ⟨fun h => ?_, ?_⟩, fun s c hs hc s0 c0 => ⟨fun x => ?_, ?_⟩,
    hasDerivAt_sin, hasDerivAt_cos, sin_zero, cos_zero⟩
  · refine ⟨f 0, fun x => ?_⟩
    have e := flat (g := fun x => f x * exp (-x ^ 2)) (fun x => by
      convert (h x).mul ((hasDerivAt_pow 2 x).neg.exp) using 1
      norm_num
      ring) x 0
    have e' : f x * exp (-x ^ 2) = f 0 := by simpa using e
    rw [← e', mul_assoc, ← exp_add]
    simp
  · rintro ⟨c, h⟩ x
    rw [show f = fun x => c * exp (x ^ 2) from funext h]
    convert ((hasDerivAt_pow 2 x).exp).const_mul c using 1
    norm_num
    ring
  · rw [circle hs hc x, s0, c0]
    norm_num
  · have z (x : ℝ) : (s x - sin x) ^ 2 + (c x - cos x) ^ 2 = 0 := by
      have := circle (u := fun x => s x - sin x) (v := fun x => c x - cos x)
        (fun x => (hs x).sub (hasDerivAt_sin x))
        (fun x => by
          convert (hc x).sub (hasDerivAt_cos x) using 1
          ring) x
      simpa [s0, c0] using this
    constructor <;> funext x
    · nlinarith [z x, sq_nonneg (s x - sin x), sq_nonneg (c x - cos x)]
    · nlinarith [z x, sq_nonneg (s x - sin x), sq_nonneg (c x - cos x)]

end Arche.Developments.UnderYourFeet.Claim10

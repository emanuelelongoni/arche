import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KeysOnAString.Claim2

/-!
Certificate for the claim `m2` of `dev.phys.observers.one-constant.keys-on-a-string`, stated in "Two
quantities, with nothing in front of you" and in the pause on two lengths. Only the values of the
functions at positive numbers are used.
-/

/-- `f(λl, λd, μt) = λμ⁻¹ f(l, d, t)` for all positive numbers: a speed that is determined by two
lengths and a time in the same way in all units. -/
def SpeedLaw (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ l d t lam mu : ℝ, 0 < l → 0 < d → 0 < t → 0 < lam → 0 < mu →
    f (lam * l) (lam * d) (mu * t) = lam * mu⁻¹ * f l d t

/-- Claim `m2`. (1) A speed determined by one length and one time is `f(1, 1) l/t`. (2) A speed
determined by two lengths and a time is `(l/t) f(1, d/l, 1)`. (3) For every function `F` with positive
values the function `(l/t) F(d/l)` is such a law, with positive values. (4) `l + d` is multiplied by
`λ` like a length, and it is not a constant times `l`. -/
theorem certificate :
    (∀ f : ℝ → ℝ → ℝ, (∀ l t lam mu : ℝ, 0 < l → 0 < t → 0 < lam → 0 < mu →
        f (lam * l) (mu * t) = lam * mu⁻¹ * f l t) →
      ∀ l t : ℝ, 0 < l → 0 < t → f l t = f 1 1 * (l / t)) ∧
    (∀ f : ℝ → ℝ → ℝ → ℝ, SpeedLaw f →
      ∀ l d t : ℝ, 0 < l → 0 < d → 0 < t → f l d t = l / t * f 1 (d / l) 1) ∧
    (∀ F : ℝ → ℝ, (∀ x, 0 < x → 0 < F x) → SpeedLaw (fun l d t => l / t * F (d / l)) ∧
      ∀ l d t : ℝ, 0 < l → 0 < d → 0 < t → 0 < l / t * F (d / l)) ∧
    (∀ l d lam : ℝ, 0 < l → 0 < d → 0 < lam → lam * l + lam * d = lam * (l + d)) ∧
    ¬∃ C : ℝ, ∀ l d : ℝ, 0 < l → 0 < d → l + d = C * l := by
  refine ⟨fun f h l t hl ht => ?_, fun f h l d t hl hd ht => ?_, fun F hF => ⟨?_, ?_⟩,
    fun l d lam _ _ _ => by ring, ?_⟩
  · have := h 1 1 l t one_pos one_pos hl ht
    rw [mul_one, mul_one] at this
    rw [this]; ring
  · have := h 1 (d / l) 1 l t one_pos (div_pos hd hl) one_pos hl ht
    rw [mul_one, mul_one, mul_div_cancel₀ _ hl.ne'] at this
    rw [this]; ring
  · intro l d t lam mu hl hd ht hlam hmu
    simp only
    rw [mul_div_mul_left _ _ hlam.ne', mul_div_mul_comm]
    ring
  · intro l d t hl hd ht
    exact mul_pos (div_pos hl ht) (hF _ (div_pos hd hl))
  · rintro ⟨C, h⟩
    have h1 := h 1 1 one_pos one_pos
    have h2 := h 1 2 one_pos two_pos
    linarith

end Arche.Developments.KeysOnAString.Claim2

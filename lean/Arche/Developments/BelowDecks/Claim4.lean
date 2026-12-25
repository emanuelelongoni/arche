import Mathlib.Algebra.Module.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.BelowDecks.Claim4

/-- Claim m4. First the two stones on a line: the difference of the ways is `c (2t - 1)`, and it grows by
`2c` when `t` grows by `1`. Then the ball at `P + t u + t² c` and the apple at `A + t² c`, in any real
vector space: the ball minus the apple is `P - A + t u`, and at the time `T` with `T u = A - P` both are
at the same place. -/
theorem certificate :
    (∀ c t : ℝ, c * t ^ 2 - c * (t - 1) ^ 2 = c * (2 * t - 1) ∧
      (c * (t + 1) ^ 2 - c * (t + 1 - 1) ^ 2) - (c * t ^ 2 - c * (t - 1) ^ 2) = 2 * c) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (P A u c : V) (T : ℝ), 0 < T → T • u = A - P →
      (∀ t : ℝ, (P + t • u + t ^ 2 • c) - (A + t ^ 2 • c) = P - A + t • u) ∧
        P + T • u + T ^ 2 • c = A + T ^ 2 • c) := by
  refine ⟨fun c t => ⟨by ring, by ring⟩, fun P A u c T _ h => ⟨fun t => by abel, ?_⟩⟩
  rw [h]; abel

end Arche.Developments.BelowDecks.Claim4

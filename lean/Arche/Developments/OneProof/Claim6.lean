import Arche.Developments.OneProof.Room

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in the
section "Undoing a lens" under the name "Room for the walk".
-/

open Metric

/-- The claim `m6`. The step `T` is defined only on the ball. -/
theorem certificate {X : Type*} [MetricSpace X] [CompleteSpace X] {a : X} {r q : ℝ} (hr : 0 < r)
    (q0 : 0 ≤ q) (q1 : q < 1) (T : closedBall a r → X)
    (h : ∀ x y, dist (T x) (T y) ≤ q * dist x y)
    (first : dist (T ⟨a, mem_closedBall_self hr.le⟩) a ≤ (1 - q) * r) :
    -- `T` does not lead out of the ball
    (∀ x, T x ∈ closedBall a r) ∧
    -- and leaves exactly one point of it alone
    ∃! x : closedBall a r, T x = x :=
  Room.room hr q0 q1 T h first

end Arche.Developments.OneProof.Claim6

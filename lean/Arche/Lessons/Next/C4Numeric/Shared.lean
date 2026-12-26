import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-!
Words shared by the certificates of the cluster `lin-numeric`: what it means to calculate with
the accuracy `u` (`lin.numeric.floating`), and the numbers `γ k` of `lin.numeric.many-roundings`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Shared

/-- `Acc u z w`: the machine gave `w` for an operation with the exact result `z`,
so `w = z (1 + δ)` with `|δ| ≤ u`. -/
def Acc (u z w : ℝ) : Prop := ∃ δ : ℝ, |δ| ≤ u ∧ w = z * (1 + δ)

/-- `γ u k = k u / (1 - k u)`. -/
noncomputable def γ (u : ℝ) (k : ℕ) : ℝ := (k * u) / (1 - k * u)

end Arche.Lessons.Next.C4Numeric.Shared

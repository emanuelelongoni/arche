import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.systems.how-many-solutions`, stated in the section "What
did we use?": the equation `4x = 4` modulo `12`, and the equation `2x = 1` among the integers.
-/

/-- The claim `m2`. -/
theorem certificate :
    -- the solutions modulo 12, four of each
    Finset.univ.filter (fun x : ZMod 12 => 4 * x = 4) = {1, 4, 7, 10} ∧
    Finset.univ.filter (fun x : ZMod 12 => 4 * x = 0) = {0, 3, 6, 9} ∧
    (Finset.univ.filter (fun x : ZMod 12 => 4 * x = 4)).card = 4 ∧
    -- the first arise from the second by adding 1
    Finset.univ.filter (fun x : ZMod 12 => 4 * x = 4) =
      (Finset.univ.filter (fun x : ZMod 12 => 4 * x = 0)).image (fun k => k + 1) ∧
    -- 4 is not a power of 12
    (∀ k : ℕ, 12 ^ k ≠ 4) ∧
    -- the integers
    (∀ x : ℤ, 2 * x = 0 ↔ x = 0) ∧
    (¬ ∃ x : ℤ, 2 * x = 1) := by
  refine ⟨by decide, by decide, by decide, by decide, fun k => ?_, fun x => by omega,
    fun ⟨x, h⟩ => by omega⟩
  rcases k with _ | k
  · decide
  · rw [pow_succ]
    omega

end Arche.Developments.LinearSystems.Claim2

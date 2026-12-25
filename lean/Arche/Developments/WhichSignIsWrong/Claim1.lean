import Arche.Lessons.Heights.Misprint

set_option autoImplicit false

namespace Arche.Developments.WhichSignIsWrong.Claim1

open Arche.Lessons.Heights.Basic Arche.Lessons.Heights.Misprint

/-!
Certificate for the claim `m1` of `dev.comb.heights.loops.which-sign-is-wrong`, stated in the section
"A mistake without a place".

`road4` is the cycle with the four vertices `0, 1, 2, 3`, and `roadSigns w` are the differences with
the value `w x` from `x` to `x + 1`.
-/

/-- The claim `m1`. If the four signs say `4` and the corrections `c 0, …, c 3` are added, the new
signs come from heights if and only if the corrections add up to `-16`. So if only the sign `i` is
changed, to `v`, they come from heights if and only if `v = -12`, whichever sign `i` is. -/
theorem certificate :
    (∀ w : Fin 4 → ℤ, IsDiff road4 (roadSigns w)) ∧
    (∀ c : Fin 4 → ℤ, FromHeights road4 (roadSigns fun x => 4 + c x) ↔
      c 0 + c 1 + c 2 + c 3 = -16) ∧
    (∀ (i : Fin 4) (v : ℤ),
      FromHeights road4 (roadSigns (Function.update (fun _ => 4) i v)) ↔ v = -12) := by
  refine ⟨roadSigns_isDiff, fun c => ?_, fun i v => ?_⟩
  · rw [round_enough, round_sum]
    omega
  · rw [round_enough, round_sum]
    fin_cases i <;> simp [Function.update] <;> omega

end Arche.Developments.WhichSignIsWrong.Claim1

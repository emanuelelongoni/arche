import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.RemaindersKeep.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.division.linear-congruence.what-remainders-keep`,
stated in the pause on multiplying by 6 modulo 15, the paragraph after it, and the last pause of
"Two clocks at once".
-/

/-- The claim `m3`. -/
theorem certificate :
    -- the values `6x` are exactly the classes of 0, 3, 6, 9, 12
    (∀ b : ZMod 15, (∃ x : ZMod 15, 6 * x = b) ↔ b ∈ ({0, 3, 6, 9, 12} : Finset (ZMod 15))) ∧
    -- these are five classes, and each is reached from exactly three classes
    ({0, 3, 6, 9, 12} : Finset (ZMod 15)).card = 5 ∧
    (∀ b ∈ ({0, 3, 6, 9, 12} : Finset (ZMod 15)),
      (Finset.univ.filter fun x : ZMod 15 => 6 * x = b).card = 3) ∧
    -- for integers `x`, `y` the classes `6x` and `6y` are equal if and only if 5 divides `x - y`
    (∀ x y : ℤ, (6 * x : ZMod 15) = 6 * y ↔ 5 ∣ x - y) ∧
    -- multiplying by 6 twice is the same as once
    (∀ x : ZMod 15, 6 * x = 6 * (6 * x)) ∧
    -- `6x` is congruent to `x` modulo 5 and to 0 modulo 3
    (∀ x : ℤ, 6 * x ≡ x [ZMOD 5] ∧ 6 * x ≡ 0 [ZMOD 3]) := by
  refine ⟨by decide, by decide, by decide, fun x y => ?_, by decide, fun x => ?_⟩
  · have h := ZMod.intCast_eq_intCast_iff (6 * x) (6 * y) 15
    push_cast at h
    rw [h]
    unfold Int.ModEq
    omega
  · unfold Int.ModEq
    omega

end Arche.Developments.RemaindersKeep.Claim3

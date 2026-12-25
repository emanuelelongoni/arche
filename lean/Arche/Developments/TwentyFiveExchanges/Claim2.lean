import Mathlib.GroupTheory.Perm.Cycle.Concrete

set_option autoImplicit false

namespace Arche.Developments.TwentyFiveExchanges.Claim2

/-!
Certificate for the claim `m2` of `dev.grp.permutations.sign.twenty-five-exchanges`, stated in the
section "Something about exchanges must be used".

In a product the factor on the right acts first. The three points of the cycle are written `0, 1, 2`
in place of `1, 2, 3`.
-/

open Equiv

/-- The claim `m2`. -/
theorem certificate :
    -- the step that moves three books round, done three times, leads back
    ((c[0, 1, 2] : Perm (Fin 3)) 0 = 1 ∧ (c[0, 1, 2] : Perm (Fin 3)) 1 = 2 ∧
      (c[0, 1, 2] : Perm (Fin 3)) 2 = 0 ∧ (c[0, 1, 2] : Perm (Fin 3)) ^ 3 = 1) ∧
    -- multiplying by an exchange on the right changes the images of its two points and no other
    (∀ (X : Type*) [DecidableEq X] (s : Perm X) (a b : X),
      (s * swap a b) a = s b ∧ (s * swap a b) b = s a ∧
        ∀ x, x ≠ a → x ≠ b → (s * swap a b) x = s x) := by
  refine ⟨by decide, fun X _ s a b => ⟨by simp, by simp, fun x ha hb => ?_⟩⟩
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne ha hb]

end Arche.Developments.TwentyFiveExchanges.Claim2

import Mathlib.Algebra.Group.Prod
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Abel

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.ana.linearise.symmetric.four-corners`, stated in the opening
and in the section "Four corners".
-/

namespace Arche.Developments.FourCorners.Claim1

/-- The sum over the four corners `a`, `a + h`, `a + k`, `a + h + k`, two with plus and two with
minus. -/
def corners {G A : Type*} [AddCommGroup G] [AddCommGroup A] (f : G → A) (a h k : G) : A :=
  f (a + h + k) - f (a + h) - f (a + k) + f a

/-- The prices of the railway. In the first place `0` is a child and `1` an adult, in the second `0`
is a short trip and `1` a long one. -/
def price : ZMod 2 × ZMod 2 → ℤ
  | (0, 0) => 2
  | (0, 1) => 5
  | (1, 0) => 3
  | (1, 1) => 9

/-- The claim `m1`. -/
theorem certificate :
    -- for all commutative groups and every map: the change along `k` after the step `h`, less the
    -- change along `k` before it, is the sum over the corners, which does not mind the order
    (∀ (G A : Type*) [AddCommGroup G] [AddCommGroup A] (f : G → A) (a h k : G),
      corners f a h k = (f (a + h + k) - f (a + h)) - (f (a + k) - f a) ∧
      corners f a h k = corners f a k h ∧
      -- so the two ways of reading give the same
      (f (a + h + k) - f (a + h)) - (f (a + k) - f a) =
        (f (a + h + k) - f (a + k)) - (f (a + h) - f a)) ∧
    -- the surcharges for adults and their difference
    (price (1, 0) - price (0, 0) = 1 ∧ price (1, 1) - price (0, 1) = 4 ∧
      (price (1, 1) - price (0, 1)) - (price (1, 0) - price (0, 0)) = 3) ∧
    -- the surcharges for the long trip and their difference
    (price (0, 1) - price (0, 0) = 3 ∧ price (1, 1) - price (1, 0) = 6 ∧
      (price (1, 1) - price (1, 0)) - (price (0, 1) - price (0, 0)) = 3) ∧
    -- both are the sum over the corners, for the steps from child to adult and from short to long
    corners price (0, 0) (1, 0) (0, 1) = 3 ∧ corners price (0, 0) (0, 1) (1, 0) = 3 := by
  refine ⟨fun G A _ _ f a h k => ⟨?_, ?_, ?_⟩, by decide, by decide, by decide, by decide⟩
  · unfold corners
    abel
  · unfold corners
    rw [add_right_comm a h k]
    abel
  · abel

end Arche.Developments.FourCorners.Claim1

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SquareRoots.Claim5

/-!
Certificate for the claim `m5` of `dev.grp.sections.cocycle.square-roots`, stated in the section
"A table that has to fit": the ten that one carries. The groups are written with `+`.
-/

/-- The projection from the remainders modulo 100 to the remainders modulo 10: it keeps the last
digit. -/
def lastDigit : ZMod 100 →+* ZMod 10 := ZMod.castHom (by norm_num) (ZMod 10)

/-- `s` chooses over each last digit one of the numbers 0 to 9. -/
def ChoosesDigits (s : ZMod 10 → ZMod 100) : Prop :=
  ∀ x, lastDigit (s x) = x ∧ (s x).val < 10

/-- The error of `x` and `y`. -/
def error (s : ZMod 10 → ZMod 100) (x y : ZMod 10) : ZMod 100 := s x + s y - s (x + y)

/-- Over each last digit there is only one choice: the digit itself. -/
theorem ChoosesDigits.eq {s : ZMod 10 → ZMod 100} (hs : ChoosesDigits s) :
    s = fun x => (x.val : ZMod 100) := by
  have key : ∀ (x : ZMod 10) (a : ZMod 100), lastDigit a = x ∧ a.val < 10 → a = x.val := by
    rintro _ a ⟨rfl, h⟩
    revert a
    decide
  exact funext fun x => key x _ (hs x)

/-- The claim `m5`. -/
theorem certificate :
    -- there is exactly one section that chooses the numbers 0 to 9
    (∃! s : ZMod 10 → ZMod 100, ChoosesDigits s) ∧
    ∀ s : ZMod 10 → ZMod 100, ChoosesDigits s →
      -- the error is 10 if the two digits add up to 10 or more, and 0 otherwise
      (∀ x y, error s x y = if 10 ≤ x.val + y.val then 10 else 0) ∧
      -- the example `7 + 8 = 15`
      (s 7 + s 8 = 15 ∧ s (7 + 8) = 5 ∧ error s 7 8 = 10) ∧
      -- in a sum of three the errors have the same sum, whichever two one adds first
      ∀ x y z, error s y z + error s x (y + z) = error s x y + error s (x + y) z := by
  refine ⟨⟨fun x => (x.val : ZMod 100), by unfold ChoosesDigits; decide,
    fun s hs => ChoosesDigits.eq hs⟩, fun s hs => ⟨?_, ?_, fun x y z => ?_⟩⟩
  · obtain rfl := hs.eq
    unfold error
    decide
  · obtain rfl := hs.eq
    unfold error
    decide
  · simp only [error, add_assoc]
    ring

end Arche.Developments.SquareRoots.Claim5

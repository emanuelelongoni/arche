import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false

namespace Arche.Developments.AlwaysAwake.Claim1

/-!
Certificate for the claim `m1` of `dev.logic.sentences.quantifiers.always-awake`, stated in the section
"A table" (the last part in the section "One for all").
-/

/-- The four people who keep watch. -/
inductive Person
  | ada | ben | cleo | dan
  deriving DecidableEq, Fintype

/-- The row of each person in the table; `1` stands for a full circle, and the columns `0` to `5` for
the hours 1 to 6. -/
def row : Person → Fin 6 → ℕ
  | .ada => ![1, 1, 0, 0, 1, 0]
  | .ben => ![0, 1, 1, 0, 0, 1]
  | .cleo => ![0, 0, 1, 1, 0, 0]
  | .dan => ![1, 0, 0, 0, 1, 1]

/-- `W x y`: the person `x` is awake in the hour `y`. -/
abbrev W (x : Person) (y : Fin 6) : Prop := row x y = 1

/-- The claim `m1`. -/
theorem certificate :
    -- for every hour there is somebody awake
    (∀ y, ∃ x, W x y) ∧
    -- nobody is awake in all hours
    (¬ ∃ x, ∀ y, W x y) ∧
    -- everybody is awake at some hour
    (∀ x, ∃ y, W x y) ∧
    -- at no hour all are awake
    (¬ ∃ y, ∀ x, W x y) ∧
    -- nobody is awake whenever Ada or Ben is
    ¬ ∃ x, ∀ y, W .ada y ∨ W .ben y → W x y := by
  decide

end Arche.Developments.AlwaysAwake.Claim1

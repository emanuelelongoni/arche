import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Arche.Developments.BoxOfGates.Claim5

/-!
Certificate for the claim `m5` of `dev.alg.laws.boolean-operations.box-of-gates`, stated in the problem
"Three nots from two".

`{0,1}` is `Fin 2`; "and" is the minimum `⊓`, "or" the maximum `⊔`, and "not `x`" is `1 - x`. All eight
positions of the three switches are tried.
-/

/-- How many of the three are `1`. -/
def number (x y z : Fin 2) : ℕ := x.val + y.val + z.val

/-- The majority, written with "and" and "or". -/
def maj (x y z : Fin 2) : Fin 2 := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)

/-- The wire `r`, with the first "not". -/
def r (x y z : Fin 2) : Fin 2 := 1 - maj x y z

/-- The wire `s`, with the second "not". -/
def s (x y z : Fin 2) : Fin 2 := 1 - ((r x y z ⊓ (x ⊔ y ⊔ z)) ⊔ (x ⊓ y ⊓ z))

/-- The claim `m5`. -/
theorem certificate (x y z : Fin 2) :
    -- `maj` is `1` if at least two of the three are
    (maj x y z = 1 ↔ 2 ≤ number x y z) ∧
    -- `r` is `1` exactly if at most one is `1`, and `s` exactly if none or two are
    (r x y z = 1 ↔ number x y z ≤ 1) ∧
    (s x y z = 1 ↔ number x y z = 0 ∨ number x y z = 2) ∧
    -- the three lamps
    1 - x = (r x y z ⊓ s x y z) ⊔ (r x y z ⊓ (y ⊔ z)) ⊔ (s x y z ⊓ y ⊓ z) ∧
    1 - y = (r x y z ⊓ s x y z) ⊔ (r x y z ⊓ (x ⊔ z)) ⊔ (s x y z ⊓ x ⊓ z) ∧
    1 - z = (r x y z ⊓ s x y z) ⊔ (r x y z ⊓ (x ⊔ y)) ⊔ (s x y z ⊓ x ⊓ y) := by
  revert x y z
  decide

end Arche.Developments.BoxOfGates.Claim5

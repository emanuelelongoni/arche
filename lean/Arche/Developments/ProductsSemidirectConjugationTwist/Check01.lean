import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check01

open Equiv

abbrev S3 := Perm (Fin 3)

-- The letters 1, 2, 3 are numbered 0, 1, 2.
def c : S3 := c[0, 1, 2]
def t : S3 := c[0, 1]

abbrev C6 := Multiplicative (ZMod 6)
def g : C6 := Multiplicative.ofAdd 1

/-- The element with coordinates `(a, b)` in each group. -/
def inS3 (a : Fin 3) (b : Fin 2) : S3 := c ^ a.val * t ^ b.val
def inC6 (a : Fin 3) (b : Fin 2) : C6 := (g ^ 2) ^ a.val * (g ^ 3) ^ b.val

set_option maxRecDepth 8000 in
/-- The rule for products in `S₃`, on all coordinates. -/
theorem rule : ∀ (i k : Fin 3) (j l : Fin 2),
    inS3 i j * inS3 k l = inS3 (i + if j = 0 then k else -k) (j + l) := by decide

set_option maxRecDepth 8000 in
/-- Each product has the keyed coordinates and no others. -/
theorem certificate :
    (∀ x : S3, ∃ a b, inS3 a b = x) ∧ (∀ x : C6, ∃ a b, inC6 a b = x) ∧
    (∀ a b, (c * t) * (c * t) = inS3 a b ↔ a = 0 ∧ b = 0) ∧
    (∀ a b, c ^ 2 * (c * t) = inS3 a b ↔ a = 0 ∧ b = 1) ∧
    (∀ a b, t * c = inS3 a b ↔ a = 2 ∧ b = 1) ∧
    (∀ a b, (c ^ 2 * t) * (c * t) = inS3 a b ↔ a = 1 ∧ b = 0) ∧
    (∀ a b, (g ^ 2 * g ^ 3) * (g ^ 2 * g ^ 3) = inC6 a b ↔ a = 2 ∧ b = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms rule
#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check01

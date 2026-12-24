import Mathlib.Data.Fin.Basic

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check09

abbrev P := Fin 13 × Fin 3

def mul (x y : P) : P := (x.1 + 3 ^ x.2.val * y.1, x.2 + y.2)

theorem certificate :
    mul (1,1) (1,1) = (4,2) ∧ mul (mul (1,1) (1,1)) (1,1) = (0,0) ∧
    mul (mul (5,0) (5,0)) (5,0) = (2,0) ∧
    mul (2,1) (8,2) = (0,0) ∧ mul (8,2) (2,1) = (0,0) := by decide

#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check09

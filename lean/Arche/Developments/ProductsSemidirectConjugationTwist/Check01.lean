import Mathlib.Data.Fin.Basic

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check01

abbrev P := Fin 3 × Fin 2

-- Exponents of c,t or g²,g³ respectively.
def mul (invert : Bool) (x y : P) : P :=
  (x.1 + (if invert && x.2 == 1 then -y.1 else y.1), x.2 + y.2)

theorem certificate :
    mul true (1,1) (1,1) = (0,0) ∧ mul true (2,0) (1,1) = (0,1) ∧
    mul true (0,1) (1,0) = (2,1) ∧ mul true (2,1) (1,1) = (1,0) ∧
    mul false (1,1) (1,1) = (2,0) := by decide

#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check01

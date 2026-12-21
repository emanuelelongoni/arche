import Mathlib.Data.Fin.Basic

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check08

abbrev P := Fin 7 × Fin 2

-- Normal form r^a s^b, with s acting by inversion.
def mul (x y : P) : P := (x.1 + (if x.2 = 0 then y.1 else -y.1), x.2 + y.2)

theorem certificate :
    mul (3,1) (5,0) = (5,1) ∧ mul (2,1) (6,1) = (3,0) ∧
    mul (6,0) (4,1) = (3,1) ∧ mul (0,1) (1,0) = (6,1) := by decide

#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check08

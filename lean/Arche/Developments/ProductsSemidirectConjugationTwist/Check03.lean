import Mathlib.Data.Fin.Basic

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check03

def valid (n t m : Nat) : Prop := Nat.gcd t n = 1 ∧ t ^ m % n = 1 % n

theorem certificate :
    valid 7 2 3 ∧ ¬ valid 7 3 3 ∧ valid 8 3 2 ∧ ¬ valid 6 2 2 ∧
    valid 9 4 3 ∧ ¬ valid 5 2 2 := by unfold valid; decide

#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check03

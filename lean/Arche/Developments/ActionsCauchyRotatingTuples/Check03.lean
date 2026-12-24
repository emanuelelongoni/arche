import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.ActionsCauchyRotatingTuples.Check03

abbrev S := Equiv.Perm (Fin 3)
def a : S := Equiv.swap 0 1
def b : S := Equiv.swap 0 2
def c : S := Equiv.swap 1 2
def r : S := finRotate 3

theorem certificate :
    a * a * 1 = 1 ∧ r * r * r = 1 ∧
    a * b * c = b ∧ a * b * c ≠ 1 ∧
    a * b * r = 1 ∧ a * a * a = a ∧ a * a * a ≠ 1 := by decide

#print axioms certificate

end Arche.Developments.ActionsCauchyRotatingTuples.Check03

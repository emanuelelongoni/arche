import Mathlib.Data.Fintype.Fin

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check04

abbrev P := Fin 3 × Fin 2

def act (h : Fin 2) (x : Fin 3) : Fin 3 :=
  if h = 0 then x else if x = 0 then 1 else if x = 1 then 0 else 2

def mul (x y : P) : P := (x.1 + act x.2 y.1, x.2 + y.2)

theorem certificate :
    (∀ n : Fin 3, ∀ h : Fin 2, mul (0,0) (n,h) = (n,h)) ∧
    mul (0,1) (0,0) ≠ (0,1) ∧
    (∀ h k x, act (h+k) x = act h (act k x)) ∧
    act 1 (0+0) ≠ act 1 0 + act 1 0 ∧
    mul (mul (0,1) (0,0)) (0,0) ≠ mul (0,1) (mul (0,0) (0,0)) := by decide

#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check04

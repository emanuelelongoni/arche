import Mathlib

namespace Arche.Developments.ProductsDirectNormalComplement.Check05

abbrev P := ZMod 3 × ZMod 2

def mul (a b : P) : P :=
  (a.1 + (if a.2 = 0 then b.1 else -b.1), a.2 + b.2)

def conj (n : ZMod 3) := mul (mul (n,0) (0,1)) (-n,0)

theorem certificate :
    (∀ n : ZMod 3, mul (n,0) (-n,0) = (0,0) ∧ mul (-n,0) (n,0) = (0,0) ∧
      conj n = (2*n,1) ∧ ((conj n).1 = 0 ↔ n = 0)) ∧
    (conj 0).1 = 0 ∧ (conj 1).1 = 2 ∧ (conj 2).1 = 1 := by decide

#print axioms certificate
end Arche.Developments.ProductsDirectNormalComplement.Check05

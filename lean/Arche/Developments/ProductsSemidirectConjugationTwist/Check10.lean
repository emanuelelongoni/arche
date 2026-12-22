import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

namespace Arche.Developments.ProductsSemidirectConjugationTwist.Check10

abbrev P := Fin 3 × Fin 2

def mul (inv : Bool) (x y : P) : P :=
  (x.1 + (if inv && x.2 == 1 then -y.1 else y.1), x.2 + y.2)

def power (inv : Bool) (x : P) : Nat → P
  | 0 => (0,0)
  | n+1 => mul inv (power inv x n) x

-- Search all positive exponents up to and including the requested order.
def count (inv : Bool) (n : Nat) : Nat :=
  (Finset.univ.filter fun x : P =>
    (List.range n |>.map Nat.succ).find? (fun k => power inv x k == (0,0)) = some n).card

set_option maxRecDepth 4000 in
theorem certificate :
    count true 2 = 3 ∧ count true 3 = 2 ∧ count true 6 = 0 ∧
    count false 2 = 1 ∧ count false 3 = 2 ∧ count false 6 = 2 := by decide

#print axioms certificate

end Arche.Developments.ProductsSemidirectConjugationTwist.Check10

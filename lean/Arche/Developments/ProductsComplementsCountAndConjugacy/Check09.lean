import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.ProductsComplementsCountAndConjugacy.Check09
set_option maxHeartbeats 4000000
abbrev P := Equiv.Perm (Fin 3)
def a : P := Equiv.swap 0 1
def b : P := Equiv.swap 0 2
def t : P := Equiv.swap 1 2
def c : P := a*t
def labels : Finset P := {1,c,c^2}
def solutions (x y : P) := labels.filter fun n => ({1,n*x} : Finset P) = {1,y}
def d (n : P) (x : Bool) := if x then n else 1
theorem certificate :
    labels.card = 3 ∧ solutions a t = {c^2} ∧ solutions b t = {c} ∧ solutions t t = {1} ∧
    (∀ n ∈ labels, ∀ x y : Bool, d n (xor x y) =
      d n x * (if x then (d n y)⁻¹ else d n y)) := by decide
#print axioms certificate
end Arche.Developments.ProductsComplementsCountAndConjugacy.Check09

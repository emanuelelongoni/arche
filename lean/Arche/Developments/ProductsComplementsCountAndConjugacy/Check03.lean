import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Developments.ProductsComplementsCountAndConjugacy.Check03
set_option maxHeartbeats 4000000
abbrev P := Equiv.Perm (Fin 3)
def a : P := Equiv.swap 0 1
def b : P := Equiv.swap 0 2
def t : P := Equiv.swap 1 2
def c : P := a*t
def labels : Finset P := {1,c,c^2}
def solutions (x y : P) := labels.filter fun n => ({1,n*x} : Finset P) = {1,y}
theorem certificate :
    labels.card = 3 ∧ solutions a t = {c^2} ∧ solutions a a = {1} ∧
    solutions a b = {c} := by decide
#print axioms certificate
end Arche.Developments.ProductsComplementsCountAndConjugacy.Check03

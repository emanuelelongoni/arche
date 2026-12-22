import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check01


-- Zero-based labels. Index the permutation powers by the additive group Fin 4.
def act (k : Fin 4) (x : Fin 7) : Fin 7 :=
  if x.val < 4 then ⟨(x.val + k.val) % 4, by omega⟩
  else if x.val < 6 then ⟨4 + (x.val + k.val) % 2, by omega⟩ else x

def size (x : Fin 7) := (Finset.univ.image fun k => act k x).card
def common := (Finset.univ.filter fun x => ∀ k, act k x = x).card

theorem certificate :
    (∀ x, act 0 x = x) ∧ (∀ i j x, act (i+j) x = act i (act j x)) ∧
    (∀ i j, act i 0 = act j 0 → i = j) ∧
    (List.finRange 7).map (act 1) = [1,2,3,0,5,4,6] ∧
    size 0 = 4 ∧ size 4 = 2 ∧ size 6 = 1 ∧ common = 1 ∧
    Fintype.card (Fin 7) - common = 6 := by
  decide +kernel

#print axioms certificate
end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check01

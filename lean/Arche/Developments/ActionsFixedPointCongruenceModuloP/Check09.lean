import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Sum

namespace Arche.Developments.ActionsFixedPointCongruenceModuloP.Check09
open MulAction

abbrev V := Fin 2 × Fin 2
abbrev Cosets := Fin 3 × Fin 2
abbrev Extended := V ⊕ Fin 2

-- The two fibres of each coordinate are the cosets of its kernel.
def coord (i : Fin 3) (g : V) : Fin 2 :=
  if i = 0 then g.2 else if i = 1 then g.1 else g.1 + g.2

def cos (g : V) (x : Cosets) : Cosets := (x.1, coord x.1 g + x.2)
def reg (g : V) : Extended → Extended := Sum.map (g + ·) id

def column {Y : Type} [Fintype Y] [DecidableEq Y] (f : V → Y → Y) : List ℕ :=
  ([(0,0),(1,0),(0,1),(1,1)] : List V).map (fun g =>
    (Finset.univ.filter fun x => f g x = x).card) ++
  [(Finset.univ.image fun x => Finset.univ.image fun g => f g x).card,
   (Finset.univ.filter fun x => ∀ g, f g x = x).card]

set_option maxHeartbeats 1000000 in
theorem certificate :
    (∀ i g, coord i g = 0 ↔ g = 0 ∨ g = (if i = 0 then (1,0) else if i = 1 then (0,1) else (1,1))) ∧
    (∀ i t, ∃ g, coord i g = t) ∧
    (∀ i g h, cos g (i, coord i h) = (i, coord i (g+h))) ∧
    (∀ x, cos 0 x = x) ∧ (∀ g h x, cos (g+h) x = cos g (cos h x)) ∧
    (∀ x, reg 0 x = x) ∧ (∀ g h x, reg (g+h) x = reg g (reg h x)) ∧
    column cos = [6,2,2,2,3,0] ∧ column reg = [6,2,2,2,3,2] := by
  decide +kernel

#print axioms certificate
end Arche.Developments.ActionsFixedPointCongruenceModuloP.Check09

import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles1.Pairs
abbrev I := Fin 6
def move (g : I × Bool) (i : I) := g.1 + if g.2 then -i else i

-- Represent each unordered pair just once, with the smaller index first.
def pairs := (Finset.univ : Finset (I × I)).filter fun p => p.1 < p.2

def gap (a b : I) := min (b-a).val (a-b).val

def related (a b c d : I) := ∃ g : I × Bool,
    (move g a = c ∧ move g b = d) ∨ (move g a = d ∧ move g b = c)

set_option maxHeartbeats 2000000 in
theorem certificate :
    Fintype.card (I × Bool) = 12 ∧
    (∀ g h, (∀ i, move g i = move h i) → g = h) ∧
    (∀ g, ∀ i j, move g i = move g j → i = j) ∧
    pairs.card = 15 ∧
    pairs.image (fun p => gap p.1 p.2) = {1,2,3} ∧
    ∀ a b c d : I, a ≠ b → c ≠ d →
      (related a b c d ↔ gap a b = gap c d) := by
  unfold related
  decide +kernel
end Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles1.Pairs

import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Diagonal
abbrev I := Fin 3
abbrev Perm := Equiv.Perm I

-- A perfect matching of side-face diagonals matches lower i with
-- upper m(i), with m a permutation having no fixed point.
def partner (m : Perm) (v : I × Bool) : I × Bool :=
  if v.2 then (m.symm v.1,false) else (m v.1,true)

def move (g : Perm × Bool) (v : I × Bool) : I × Bool := (g.1 v.1,xor g.2 v.2)

set_option maxHeartbeats 2000000 in
lemma sign (m : Perm) (h : ∀ i, m i ≠ i) (g : Perm × Bool)
    (keep : ∀ v, move g (partner m v) = partner m (move g v)) :
    g.1.sign = if g.2 then -1 else 1 := by
  revert m g
  decide +kernel

lemma fixed (i j : I) (ne : i ≠ j) (g : Perm × Bool)
    (a : move g (i,false) = (i,false)) (b : move g (j,true) = (j,true)) :
    g = (1,false) := by
  revert i j g
  decide +kernel
end Arche.Lessons.Astra.ClaimsDevChemShapesThreeClampsLeftAndRight1.Diagonal

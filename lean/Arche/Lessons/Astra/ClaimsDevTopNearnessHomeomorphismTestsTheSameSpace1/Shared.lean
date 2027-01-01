import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Shared
open scoped unitInterval
abbrev Graph := List (ℕ × ℕ)
abbrev Edge (G : Graph) := Fin G.length
abbrev Dart (G : Graph) := Edge G × Bool
def tag (G : Graph) (d : Dart G) : ℕ :=
  if d.2 then (G.get d.1).2 else (G.get d.1).1
def tip (b : Bool) : I := if b then 1 else 0
def labels (G : Graph) := Finset.univ.image (tag G)
def degree (G : Graph) (v : ℕ) := (Finset.univ.filter fun d => tag G d = v).card
def count (G : Graph) (n : ℕ) := ((labels G).filter fun v => degree G v = n).card

structure Atlas (X : Type) [TopologicalSpace X] (G : Graph) where
  arc : Edge G → I → X
  cont : ∀ i, Continuous (arc i)
  onto : ∀ x, ∃ i t, arc i t = x
  eq : ∀ i t j u, arc i t = arc j u ↔
    (i = j ∧ t = u) ∨ ∃ b c, t = tip b ∧ u = tip c ∧ tag G (i,b) = tag G (j,c)

def circle : Graph := [(0,0)]
def theta : Graph := [(0,1),(0,1),(0,1)]
def line : Graph := [(0,1)]
def extra : Graph := [(0,1),(2,2)]

end Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Shared

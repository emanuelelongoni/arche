import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevChemShapesTwoFormsGreenAndViolet2.Labels

set_option maxHeartbeats 250000
set_option maxRecDepth 8000

abbrev V := Fin 6
-- Number the corners as in chem.shapes.six-alike. For the octahedron
-- i and i+3 are the two ends of one coordinate axis.
def move (k : V) (b : Bool) (i : V) : V := if b then k - i else k + i

-- The three axes may be permuted and their signs chosen independently.
-- Modulo three, translations and reversals give all six axis permutations.
def signedMove (k : Fin 3) (b : Bool) (e : Fin 8) (i : V) : V :=
  let j := move ⟨k.val, by omega⟩ b i
  if e.val.testBit (j.val % 3) then j + 3 else j

def hexagon (f : V → V) := ∃ k b, f = move k b

def octahedron (f : V → V) := ∃ k b e, f = signedMove k b e


-- Two X sites in increasing order followed by a distinguished Y site.
-- The remaining three sites are unmarked.
abbrev Label := V × V × V
abbrev valid (L : Label) := L.1 < L.2.1 ∧ L.1 ≠ L.2.2 ∧ L.2.1 ≠ L.2.2
abbrev hit (f : V → V) (L : Label) (x y z : V) :=
  f L.2.2 = z ∧ ((f L.1 = x ∧ f L.2.1 = y) ∨ (f L.1 = y ∧ f L.2.1 = x))

def ExactCount (G : (V → V) → Prop) (n : ℕ) : Prop :=
  ∃ reps : Fin n → Label, (∀ j, valid (reps j)) ∧
    ∀ x y z : V, valid (x,y,z) → ∃! j : Fin n, ∃ f, G f ∧ hit f (reps j) x y z

theorem ringCount : ExactCount hexagon 6 := by
  refine ⟨![(1,2,0),(1,3,0),(1,4,0),(1,5,0),(2,3,0),(2,4,0)], by decide, ?_⟩
  have eq : ∀ a x y z, (∃ f, hexagon f ∧ hit f a x y z) ↔ ∃ k b, hit (move k b) a x y z := by
    intro a x y z
    constructor
    · rintro ⟨_, ⟨k,b,rfl⟩, h⟩
      exact ⟨k,b,h⟩
    · rintro ⟨k,b,h⟩
      exact ⟨_, ⟨k,b,rfl⟩, h⟩
  simp only [eq, ExistsUnique]
  decide +kernel

theorem octCount : ExactCount octahedron 3 := by
  refine ⟨![(1,4,0),(1,3,0),(1,2,0)], by decide, ?_⟩
  have eq : ∀ a x y z, (∃ f, octahedron f ∧ hit f a x y z) ↔
      ∃ k b e, hit (signedMove k b e) a x y z := by
    intro a x y z
    constructor
    · rintro ⟨_, ⟨k,b,e,rfl⟩, h⟩
      exact ⟨k,b,e,h⟩
    · rintro ⟨k,b,e,h⟩
      exact ⟨_, ⟨k,b,e,rfl⟩, h⟩
  simp only [eq, ExistsUnique]
  decide +kernel

theorem counts : ExactCount octahedron 3 ∧ ExactCount hexagon 6 :=
  ⟨octCount, ringCount⟩

end Arche.Lessons.Astra.ClaimsDevChemShapesTwoFormsGreenAndViolet2.Labels

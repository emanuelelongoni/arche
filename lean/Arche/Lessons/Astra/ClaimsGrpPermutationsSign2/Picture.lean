import Mathlib
namespace Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Picture
open Equiv Equiv.Perm
abbrev Row := Fin 5 → Fin 5
def inv (f : Row) : ℕ :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ f p.2 < f p.1).card

def exampleRow : Perm (Fin 5) := swap 0 1 * swap 0 3 * swap 0 4 * swap 0 2

theorem row :
    (∀ i, exampleRow i = ![2,0,4,1,3] i) ∧ inv exampleRow = 4 ∧ sign exampleRow = 1 := by
  refine ⟨by decide,by decide,?_⟩
  simp [exampleRow,sign_swap]

/-- Normalized x coordinates of each strand at successive cubic endpoints. -/
def start : Row := ![0,1,2,3,4]
def finish : Row := ![1,2,0,4,3]
def left : List Row := [start,![0,2,1,3,4],![1,2,0,3,4],finish]
def right : List Row := [start,![0,1,2,4,3],![0,2,1,4,3],![0,3,1,4,2],
  ![0,2,1,4,3],finish,![2,1,0,4,3],finish]

def crosses (a b : Row) (i j : Fin 5) := (a i < a j ∧ b j < b i) ∨ (a j < a i ∧ b i < b j)
instance (a b : Row) (i j : Fin 5) : Decidable (crosses a b i j) := by unfold crosses; infer_instance

def count (a b : Row) : ℕ :=
  (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ crosses a b p.1 p.2).card
def total (l : List Row) := ((l.zip l.tail).map fun t => count t.1 t.2).sum

theorem picture :
    left.head? = some start ∧ right.head? = some start ∧
    left.getLast? = some finish ∧ right.getLast? = some finish ∧
    Function.Bijective finish ∧ inv finish = 3 ∧ total left = 3 ∧ total right = 7 := by
  refine ⟨rfl,rfl,rfl,rfl,Finite.injective_iff_bijective.mp ?_,by decide,by decide,by decide⟩
  unfold Function.Injective
  decide

end Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Picture

import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Halves
-- false is L and true is R. The invariant counts right halves.
abbrev Pair := Bool × Bool
def code : Pair → Fin 3
  | (false,false) => 0
  | (true,true) => 2
  | _ => 1

def exchange : Setoid Pair := Setoid.ker code
abbrev Form := Quotient exchange
def form (p : Pair) : Form := Quotient.mk exchange p
def reflect (p : Pair) : Pair := (!p.1,!p.2)

def mirror : Form → Form :=
  Quotient.map reflect (by
    change ∀ ⦃p q : Pair⦄, code p = code q → code (reflect p) = code (reflect q)
    decide)

def classify : Form ≃ Fin 3 where
  toFun := Quotient.lift code (fun _ _ h => h)
  invFun i := form (![ (false,false),(false,true),(true,true) ] i)
  left_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      change code (![ (false,false),(false,true),(true,true) ] (code p)) = code p
      revert p
      decide
  right_inv := by
    intro i
    fin_cases i <;> rfl

theorem certificate :
    (∀ x y : Pair, form x = form y ↔ x = y ∨ x.swap = y) ∧
    Nat.card Form = 3 ∧
    (∀ x, mirror (form x) = form (reflect x)) ∧
    mirror (form (false,false)) = form (true,true) ∧
    mirror (form (true,true)) = form (false,false) ∧
    mirror (form (false,true)) = form (false,true) ∧
    (∀ z, mirror z = z ↔ z = form (false,true)) := by
  have same (x y : Pair) : form x = form y ↔ code x = code y :=
    classify.injective.eq_iff.symm
  refine ⟨?_,(Nat.card_congr classify).trans (Nat.card_fin 3),fun _ => rfl,
    rfl,rfl,(same _ _).mpr rfl,?_⟩
  · simp only [same]
    decide
  intro z
  induction z using Quotient.inductionOn with
  | _ p =>
    change form (reflect p) = form p ↔ form p = form (false,true)
    rw [same,same]
    revert p
    decide
end Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Halves

import Mathlib
import Arche.Lessons.Knots.Colouring

namespace Arche.Lessons.Knots.Trefoil
open Diagram

open Colouring
abbrev F := ZMod 3

theorem triple (a b c : F) : 2*a-b=c ↔ a+b+c=0 := by
  revert a b c
  decide

theorem equations (s : Bool) (f : Fin 3 → F) :
    Valid fox (twist s) f ↔ f 0 + f 1 + f 2 = 0 := by
  simp only [twist, Valid, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, holds, wire, fox, triple]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, by linear_combination h, by linear_combination h⟩

def choices (s : Bool) : Colors 3 (twist s) ≃ F × F where
  toFun f := (f.val 0, f.val 1)
  invFun p := ⟨![p.1,p.2,-(p.1+p.2)], (equations ..).mpr (by simp)⟩
  left_inv f := by
    have h := (equations ..).mp f.property
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · change -(f.val 0 + f.val 1) = f.val 2
      linear_combination -h
  right_inv _ := rfl

/-- top.knots.trefoil.proof. Two free colours give nine solutions. -/
theorem nine (s : Bool) : count 3 (twist s) = 9 := by
  exact (Nat.card_congr (choices s)).trans (by rw [Nat.card_eq_fintype_card]; decide)

/-- top.knots.trefoil.proof. Both choices of handedness differ from a circle. -/
theorem distinct (s : Bool) : ¬ Chain (twist s) circle := by
  intro h
  have e := invariant 3 h
  rw [nine, circle_count] at e
  contradiction

/-- top.knots.trefoil.proof. The three crossing equations collapse to one. -/
theorem certificate (s : Bool) :
    count 3 (twist s) = 9 ∧ count 3 circle = 3 ∧ ¬ Chain (twist s) circle :=
  ⟨nine s,circle_count 3,distinct s⟩

end Arche.Lessons.Knots.Trefoil

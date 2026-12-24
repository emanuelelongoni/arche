import Mathlib
import Arche.Lessons.Knots.Linking
import Arche.Lessons.Knots.Trefoil

namespace Arche.Lessons.Knots.FalseLinking
open Diagram

open Colouring
abbrev F := ZMod 3
def a : Wire (Fin 5) := ⟨0,0⟩
def b : Wire (Fin 5) := ⟨1,0⟩
def c : Wire (Fin 5) := ⟨2,1⟩
def d : Wire (Fin 5) := ⟨3,1⟩
def e : Wire (Fin 5) := ⟨4,1⟩

def whitehead : Code (Fin 5) :=
  [.cross true a c d, .cross true d e c, .cross true c b a,
   .cross false e a b, .cross false b d e]

/-- top.knots.false-linking.witness. Crossings 1,5 and 3,4 cancel. -/
theorem zero : Linking.lk 0 1 whitehead = 0 := by
  have h : Linking.signs 0 1 whitehead = [true,true,false,false] := by decide
  rw [Linking.lk,h]
  norm_num [Linking.total,Linking.value]

theorem equations (f : Fin 5 → F) :
    Valid fox whitehead f ↔
      2*f 0-f 2=f 3 ∧ 2*f 3-f 4=f 2 ∧ 2*f 2-f 1=f 0 ∧
      2*f 4-f 0=f 1 ∧ 2*f 1-f 3=f 4 := by
  simp [Valid,whitehead,a,b,c,d,e,holds,fox]

theorem same (f : Colors 3 whitehead) : ∀ i, f.val i = f.val 2 := by
  obtain ⟨i,j,k,l,m⟩ := (equations _).mp f.property
  have n : (2 : F) ≠ 0 := by decide
  have ce : f.val 4 = f.val 2 := mul_left_cancel₀ n (by linear_combination l-k)
  have dc : f.val 3 = f.val 2 := mul_left_cancel₀ n (by linear_combination j+ce)
  have ac : f.val 0 = f.val 2 := mul_left_cancel₀ n (by linear_combination i+dc)
  have bc : f.val 1 = f.val 2 := mul_left_cancel₀ n (by linear_combination m+dc+ce)
  intro x
  fin_cases x
  · exact ac
  · exact bc
  · rfl
  · exact dc
  · exact ce

def constants : Colors 3 whitehead ≃ F where
  toFun f := f.val 2
  invFun x := ⟨fun _ => x, (equations _).mpr (by simp [two_mul])⟩
  left_inv f := Subtype.ext (funext fun i => (same f i).symm)
  right_inv _ := rfl

variable {A : Type}
def isolated (g : A → Bool) : Patch A → Prop
  | .straight x y | .curl _ x y => g x.label = g y.label
  | .cross _ x y z | .pair _ x y z =>
    g x.label = g y.label ∧ g y.label = g z.label
  | .slide _ _ _ x y z v w =>
    g x.label = g y.label ∧ g y.label = g z.label ∧
    g z.label = g v.label ∧ g v.label = g w.label

def Split (D : Code A) :=
  ∃ g : A → Bool, Function.Surjective g ∧ ∀ p ∈ D, isolated g p

theorem independent {D : Code A} (h : Split D) :
    Nonempty ((Bool → F) ↪ Colors 3 D) := by
  obtain ⟨g,hg,hp⟩ := h
  have valid (u : Bool → F) : Valid fox D (u ∘ g) := by
    intro p h
    have r := hp p h
    cases p <;> simp only [isolated] at r <;>
      simp [holds,fox,r,two_mul]
  refine ⟨⟨fun u => ⟨u ∘ g,valid u⟩, ?_⟩⟩
  intro u v eq
  funext t
  obtain ⟨i,rfl⟩ := hg t
  exact congrFun (congrArg Subtype.val eq) i

/-- top.knots.false-linking.witness. Three colours cannot accommodate nine choices. -/
theorem obstruction : count 3 whitehead = 3 ∧
    ∀ {A : Type} (D : Code A), Chain whitehead D → ¬ Split D := by
  refine ⟨(Nat.card_congr constants).trans (by rw [Nat.card_eq_fintype_card]; decide), ?_⟩
  intro B D h s
  let i := (independent s).some
  let j := (correspondence (rules 3) h).some.symm.trans constants
  have e := Fintype.card_le_of_injective _ (j.injective.comp i.injective)
  revert e
  decide

/-- top.knots.false-linking.witness. Vanishing linking number with no split representative. -/
theorem certificate : Linking.lk 0 1 whitehead = 0 ∧ count 3 whitehead = 3 ∧
    ∀ {A : Type} (D : Code A), Chain whitehead D → ¬ Split D :=
  ⟨zero,obstruction⟩

end Arche.Lessons.Knots.FalseLinking

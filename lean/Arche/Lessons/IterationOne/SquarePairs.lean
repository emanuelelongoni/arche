import Mathlib
import Arche.Lessons.IterationOne.StabilizerSlip
namespace Arche.Lessons.IterationOne.SquarePairs
open StabilizerSlip
open DihedralGroup
set_option maxHeartbeats 800000
abbrev A := Multiplicative (ZMod 6)
abbrev D := DihedralGroup 4
abbrev P := Fin 6
-- First three points, next two points, singleton.
def power (g : A) (x : P) : P :=
  let j := g.toAdd.val
  if x.val < 3 then ⟨(x.val+j)%3,by omega⟩
  else if x.val < 5 then ⟨3+(x.val+j-3)%2,by omega⟩ else x

instance cycles : MulAction A P where
  smul := power
  one_smul := by decide
  mul_smul := by decide

-- Side i starts at i, diagonal i joins i to i+2.
def move (g : D) (x : P) : P :=
  let i := x.val
  let k := match g with
    | r j => i + j.val
    | sr j => 12 - i - j.val - (if i < 4 then 1 else 0)
  if i < 4 then ⟨k%4,by omega⟩ else ⟨4+k%2,by omega⟩

instance square : MulAction D P where
  smul := move
  one_smul := by decide
  mul_smul := by decide

def block (x : P) := if x.val < 3 then 0 else if x.val < 5 then 1 else 2
def fixed (g : A) := (![6,1,3,4,3,1] : Fin 6 → ℕ) ⟨g.toAdd.val,g.toAdd.val_lt⟩
def pairs : D → ℕ
  | r j => if j = 0 then 6 else if j = 2 then 2 else 0
  | sr _ => 2

/-- x.grp.actions.orbit-counting.01.solution -/
theorem counts :
    (∀ g : A, f A P g = fixed g) ∧ N A P = 3 ∧
    (∀ x y : P, (∃ g : A, g • x = y) ↔ block x = block y) ∧
    (∀ g : D, f D P g = pairs g) ∧ N D P = 2 ∧
    (∀ x y : P, (∃ g : D, g • x = y) ↔ (x.val < 4 ↔ y.val < 4)) := by
  have a : ∀ g : A, f A P g = fixed g := by
    simp_rw [StabilizerSlip.count]
    decide
  have b := average A P
  simp_rw [a] at b
  rw [show ∑ g : A, fixed g = 18 by decide, show Fintype.card A = 6 by decide] at b
  have c : ∀ g : D, f D P g = pairs g := by
    simp_rw [StabilizerSlip.count]
    decide
  have d := average D P
  simp_rw [c] at d
  rw [show ∑ g : D, pairs g = 16 by decide, show Fintype.card D = 8 by decide] at d
  exact ⟨a,by omega,by decide,c,by omega,by decide⟩
end Arche.Lessons.IterationOne.SquarePairs

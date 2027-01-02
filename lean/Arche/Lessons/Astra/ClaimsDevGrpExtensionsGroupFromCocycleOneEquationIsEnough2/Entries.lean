import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

/-! Drill `dev.grp.extensions.group-from-cocycle.one-equation-is-enough/allowed-entries`. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough2.Entries

variable {n : ℕ}

/-- Write the two-element group additively, with e = 0 and t = 1. -/
def act (u : ZMod n) (x : ZMod 2) (a : ZMod n) := if x = 0 then a else u * a

/-- The normalised table with entry m at (t,t). -/
def table (m : ZMod n) (x y : ZMod 2) := if x = 0 ∨ y = 0 then 0 else m

def equation (u m : ZMod n) (x y z : ZMod 2) : Prop :=
  act u x (table m y z) + table m x (y + z) = table m x y + table m (x + y) z

def allowed (u m : ZMod n) : Prop := ∀ x y z, equation u m x y z

private lemma alternatives (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x

/-- All four multipliers square to one, so multiplication by each gives an action. -/
lemma action (u : ZMod n) (hu : u * u = 1) :
    (∀ a, act u 0 a = a) ∧ (∀ x y a, act u (x+y) a = act u x (act u y a)) ∧
    ∀ x a b, act u x (a+b) = act u x a + act u x b := by
  refine ⟨fun a => rfl, fun x y a => ?_, fun x a b => ?_⟩
  · rcases alternatives x with rfl | rfl <;> rcases alternatives y with rfl | rfl <;>
      simp [act,show (1 : ZMod 2) + 1 = 0 by decide,← mul_assoc,hu]
  · rcases alternatives x with rfl | rfl <;> simp [act,mul_add]

/-- Every triple involving e works, and the remaining triple tests the fixed points. -/
lemma fixed (u m : ZMod n) : allowed u m ↔ u * m = m := by
  constructor
  · intro h
    simpa [equation,act,table,show (1 : ZMod 2) + 1 = 0 by decide] using h 1 1 1
  · intro h x y z
    rcases alternatives x with rfl | rfl <;> rcases alternatives y with rfl | rfl <;>
      rcases alternatives z with rfl | rfl <;>
        simp [equation,act,table,show (1 : ZMod 2) + 1 = 0 by decide,h]

private lemma count [NeZero n] (u : ZMod n) :
    Nat.card {m : ZMod n // allowed u m} =
      (Finset.univ.filter fun m : ZMod n => u*m = m).card := by
  simp only [fixed]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun m => by simp) |>.trans
    (Nat.card_eq_finsetCard _)

/-- The four counts, the accepted entries, and the reductions to 2m = 0. -/
theorem allowed_entries :
    (∀ (k : ℕ) (u m : ZMod k), allowed u m ↔ u * m = m) ∧
    ((-1 : ZMod 10) * (-1) = 1 ∧ (-1 : ZMod 9) * (-1) = 1 ∧
      (1 : ZMod 10) * 1 = 1 ∧ (3 : ZMod 8) * 3 = 1) ∧
    (∀ m : ZMod 10, (allowed (-1) m ↔ 2*m = 0) ∧ (allowed (-1) m ↔ m = 0 ∨ m = 5)) ∧
    (∀ m : ZMod 9, allowed (-1) m ↔ m = 0) ∧
    (∀ m : ZMod 10, allowed 1 m) ∧
    (∀ m : ZMod 8, (allowed 3 m ↔ 2*m = 0) ∧ (allowed 3 m ↔ m = 0 ∨ m = 4)) ∧
    Nat.card {m : ZMod 10 // allowed (-1) m} = 2 ∧
    Nat.card {m : ZMod 9 // allowed (-1) m} = 1 ∧
    Nat.card {m : ZMod 10 // allowed 1 m} = 10 ∧
    Nat.card {m : ZMod 8 // allowed 3 m} = 2 := by
  refine ⟨fun _ => fixed, ?_⟩
  rw [count,count,count,count]
  simp only [fixed]
  decide

end Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough2.Entries

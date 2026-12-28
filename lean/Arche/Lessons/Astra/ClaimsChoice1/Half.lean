import Mathlib

namespace Arche.Lessons.Astra.ClaimsChoice1.Half
universe u v
variable {A : Type u} {B : Type v}

abbrev Shoe (A : Type u) (B : Type v) := (A ⊕ B) × Bool

def flip (x : Shoe A B) : Shoe A B := (x.1, !x.2)

def red (x : Shoe A B) : Prop := x.1.isLeft = true

@[simp] lemma flip_flip (x : Shoe A B) : flip (flip x) = x := by simp [flip]
@[simp] lemma red_flip (x : Shoe A B) : red (flip x) ↔ red x := Iff.rfl

variable (e : A × Bool ≃ B × Bool)

def tie : Shoe A B → Shoe A B
  | (.inl a, i) => (.inr (e (a,i)).1, (e (a,i)).2)
  | (.inr b, i) => (.inl (e.symm (b,i)).1, (e.symm (b,i)).2)

@[simp] lemma twice (x : Shoe A B) : tie e (tie e x) = x := by
  rcases x with ⟨a|b,i⟩ <;> simp [tie]

@[simp] lemma red_tie (x : Shoe A B) : red (tie e x) ↔ ¬ red x := by
  rcases x with ⟨a|b,i⟩ <;> simp [red,tie]

/-- Walk from an outgoing shoe to an outgoing shoe, skipping a balanced block
of people. Its first person points forward, its partner points backward. -/
inductive Skip : Shoe A B → Shoe A B → Prop where
  | nil (x) : Skip x x
  | cons {x y z} (hx : (tie e x).2 = false)
      (inner : Skip (flip (tie e x)) y) (hy : (tie e y).2 = true)
      (rest : Skip (flip (tie e y)) z) : Skip x z

variable {e}

lemma Skip.trans {x y z : Shoe A B} (h : Skip e x y) (g : Skip e y z) : Skip e x z := by
  induction h with
  | nil => exact g
  | cons hx i hy r _ ih => exact .cons hx i hy (ih g)

lemma Skip.reverse {x y : Shoe A B} (h : Skip e x y) : Skip e (tie e y) (tie e x) := by
  induction h with
  | nil => exact .nil _
  | @cons x y z hx i hy r ih jh =>
    apply jh.trans
    apply Skip.cons (y := tie e (flip (tie e x)))
    · rw [twice]; simp [flip,hy]
    · rw [twice,flip_flip]; exact ih
    · rw [twice]; simp [flip,hx]
    · rw [twice,flip_flip]; exact .nil _

lemma Skip.same {x y : Shoe A B} (h : Skip e x y) : red y ↔ red x := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih jh =>
    rw [jh,red_flip,red_tie,ih,red_flip,red_tie]
    exact ⟨fun h => by rcases x with ⟨a|b,i⟩ <;> simp_all [red], fun h f => f h⟩

lemma Skip.unique {x y : Shoe A B} (h : Skip e x y) (hy : (tie e y).2 = true)
    {z : Shoe A B} (g : Skip e x z) (hz : (tie e z).2 = true) : y = z := by
  induction h generalizing z with
  | nil =>
    cases g with
    | nil => rfl
    | cons hx _ _ _ => simp [hx] at hy
  | cons hx i ha r ih jh =>
    cases g with
    | nil => simp [hx] at hz
    | cons _ u hb v =>
      cases ih ha u hb
      exact jh hy v hz

#print axioms Skip.same
#print axioms red_tie
#print axioms WellFounded.fix
#print axioms Nat.le_add_left
#print axioms Nat.add_right_comm
#print axioms Nat.strongRecOn
#print axioms Function.iterate_add_apply
#print axioms Nat.mod_two_eq_zero_or_one
#print axioms Nat.succ_le_succ
#print axioms Nat.le_of_not_gt
#print axioms Nat.not_le
#print axioms Decidable.not_not
#print axioms Nat.findX
#print axioms Nat.le_induction

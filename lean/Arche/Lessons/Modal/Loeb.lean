import Mathlib.Tactic

/-!
Löb's theorem for an abstract set of sentences with `⊥`, `→` and a map `□`.
A tautology in `⊥` and `→` is what arises from a propositional formula that is true for all truth
values, if sentences are put in place of its variables.
-/

namespace Arche.Lessons.Modal.Loeb

/-- Propositional formulas in `⊥` and `→`. -/
inductive P where
  | var : ℕ → P
  | bot : P
  | imp : P → P → P

/-- The truth value of a propositional formula. -/
def P.val (v : ℕ → Prop) : P → Prop
  | var n => v n
  | bot => False
  | imp a b => a.val v → b.val v

/-- A set of sentences with the false, implication and a box. -/
structure Sentences (S : Type*) where
  /-- the false sentence -/
  bot : S
  /-- implication -/
  imp : S → S → S
  /-- the box -/
  box : S → S

variable {S : Type*} (X : Sentences S)

/-- `¬A` -/
def Sentences.neg (a : S) : S := X.imp a X.bot
/-- `A ∧ B` -/
def Sentences.and (a b : S) : S := X.neg (X.imp a (X.neg b))
/-- `A ↔ B` -/
def Sentences.iff (a b : S) : S := X.and (X.imp a b) (X.imp b a)

/-- Put sentences in place of the variables of a propositional formula. -/
def Sentences.put (s : ℕ → S) : P → S
  | .var n => s n
  | .bot => X.bot
  | .imp a b => X.imp (Sentences.put s a) (Sentences.put s b)

/-- The assumptions of the atom on the set `T` of theorems, without the diagonal sentences. -/
structure Theorems (T : Set S) : Prop where
  taut : ∀ f : P, (∀ v, f.val v) → ∀ s, X.put s f ∈ T
  mp : ∀ {a b}, a ∈ T → X.imp a b ∈ T → b ∈ T
  /-- condition (1) -/
  nec : ∀ {a}, a ∈ T → X.box a ∈ T
  /-- condition (2) -/
  dist : ∀ a b, X.imp (X.box (X.imp a b)) (X.imp (X.box a) (X.box b)) ∈ T
  /-- condition (3) -/
  four : ∀ a, X.imp (X.box a) (X.box (X.box a)) ∈ T

/-- Diagonal sentences exist. -/
def Diagonal (T : Set S) : Prop := ∀ a, ∃ g, X.iff g (X.imp (X.box g) a) ∈ T

variable {X} {T : Set S} (h : Theorems X T)
include h

/-- The four sentences `a, b, c, d` as values of the variables. -/
def four4 (a b c d : S) : ℕ → S
  | 0 => a | 1 => b | 2 => c | _ => d

local infixr:60 " ⟶ " => P.imp

/-! Tautological consequences that are used. -/

lemma fst {a b : S} (k : X.iff a b ∈ T) : X.imp a b ∈ T :=
  h.mp k (h.taut (((((.var 0 ⟶ .var 1) ⟶ (.var 1 ⟶ .var 0) ⟶ .bot) ⟶ .bot)) ⟶ (.var 0 ⟶ .var 1))
    (by intro v; simp only [P.val]; tauto) (four4 a b a a))

lemma snd {a b : S} (k : X.iff a b ∈ T) : X.imp b a ∈ T :=
  h.mp k (h.taut (((((.var 0 ⟶ .var 1) ⟶ (.var 1 ⟶ .var 0) ⟶ .bot) ⟶ .bot)) ⟶ (.var 1 ⟶ .var 0))
    (by intro v; simp only [P.val]; tauto) (four4 a b a a))

lemma trans {a b c : S} (k : X.imp a b ∈ T) (l : X.imp b c ∈ T) : X.imp a c ∈ T :=
  h.mp l (h.mp k (h.taut ((.var 0 ⟶ .var 1) ⟶ (.var 1 ⟶ .var 2) ⟶ .var 0 ⟶ .var 2)
    (by intro v; simp only [P.val]; tauto) (four4 a b c c)))

/-- From `a → (b → c)` and `a → b` follows `a → c`. -/
lemma ap {a b c : S} (k : X.imp a (X.imp b c) ∈ T) (l : X.imp a b ∈ T) : X.imp a c ∈ T :=
  h.mp l (h.mp k (h.taut ((.var 0 ⟶ .var 1 ⟶ .var 2) ⟶ (.var 0 ⟶ .var 1) ⟶ .var 0 ⟶ .var 2)
    (by intro v; simp only [P.val]; tauto) (four4 a b c c)))

/-- `□H` and `□B` together imply `□□B`, then `□□A`, and then `□A`. -/
lemma chain {x b b' c d : S} (k : X.imp x (X.imp b' c) ∈ T) (l : X.imp b b' ∈ T)
    (m : X.imp b (X.imp c d) ∈ T) : X.imp x (X.imp b d) ∈ T :=
  h.mp m (h.mp l (h.mp k (h.taut
    ((.var 0 ⟶ .var 2 ⟶ .var 3) ⟶ (.var 1 ⟶ .var 2) ⟶ (.var 1 ⟶ .var 3 ⟶ .var 4) ⟶
      .var 0 ⟶ .var 1 ⟶ .var 4)
    (by intro v; simp only [P.val]; tauto)
    (fun | 0 => x | 1 => b | 2 => b' | 3 => c | _ => d))))

lemma boxed {a b : S} (k : X.imp a b ∈ T) : X.imp (X.box a) (X.box b) ∈ T :=
  h.mp (h.nec k) (h.dist a b)

/-- Step 1. -/
lemma diagonal_sentence {g a : S} (k : X.iff g (X.imp (X.box g) a) ∈ T) :
    X.imp (X.box g) (X.box a) ∈ T := by
  have h1 : X.imp (X.box g) (X.box (X.imp (X.box g) a)) ∈ T := boxed h (fst h k)
  have h2 : X.imp (X.box g) (X.imp (X.box (X.box g)) (X.box a)) ∈ T := trans h h1 (h.dist _ _)
  exact ap h h2 (h.four g)

/-- Step 2, part (a). -/
lemma loeb_rule (e : Diagonal X T) {a : S} (k : X.imp (X.box a) a ∈ T) : a ∈ T := by
  obtain ⟨g, hg⟩ := e a
  have h1 : X.imp (X.box g) a ∈ T := trans h (diagonal_sentence h hg) k
  have h2 : g ∈ T := h.mp h1 (snd h hg)
  exact h.mp (h.nec h2) h1

/-- Step 3, part (b). -/
lemma loeb_formula (e : Diagonal X T) (a : S) :
    X.imp (X.box (X.imp (X.box a) a)) (X.box a) ∈ T := by
  set b := X.imp (X.box a) a with hb
  apply loeb_rule h e
  have h1 : X.imp (X.box (X.imp (X.box b) (X.box a)))
      (X.imp (X.box (X.box b)) (X.box (X.box a))) ∈ T := h.dist _ _
  have h2 : X.imp (X.box b) (X.imp (X.box (X.box a)) (X.box a)) ∈ T := h.dist _ _
  exact chain h h1 (h.four b) h2

/-- `logic.modal.loeb.proof`: Löb's theorem (a), its formal version (b), and the statement (c)
on consistency, from the conditions (1), (2), (3) and diagonal sentences. -/
theorem loeb (e : Diagonal X T) :
    (∀ a, X.imp (X.box a) a ∈ T → a ∈ T) ∧
    (∀ a, X.imp (X.box (X.imp (X.box a) a)) (X.box a) ∈ T) ∧
    (X.bot ∉ T → X.neg (X.box X.bot) ∉ T) :=
  ⟨fun _ => loeb_rule h e, loeb_formula h e, fun c k => c (loeb_rule h e k)⟩

end Arche.Lessons.Modal.Loeb

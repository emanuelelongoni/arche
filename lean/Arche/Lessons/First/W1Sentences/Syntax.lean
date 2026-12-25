import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Function.Basic

/-!
# Languages, terms, formulas and truth

The definitions of `logic.sentences.language`, `logic.sentences.truth` and `logic.sentences.substitution`,
shared by the certificates of this folder. Variables are natural numbers and keep their names, so that a
variable of an inserted term can be caught by a quantifier, as in the text.
-/

namespace Arche.Lessons.First.W1Sentences.Syntax

universe u v w

/-- Function symbols and relation symbols, each with its number of places. -/
structure Language where
  Fn : ℕ → Type u
  Rel : ℕ → Type v

variable {L : Language.{u, v}}

/-- Terms: variables, and function symbols applied to terms. Constants have no places. -/
inductive Term (L : Language.{u, v}) : Type u
  | var : ℕ → Term L
  | app : {k : ℕ} → L.Fn k → (Fin k → Term L) → Term L

/-- Formulas. `¬ φ` stands for `φ → ⊥`. -/
inductive Formula (L : Language.{u, v}) : Type (max u v)
  | bot : Formula L
  | eq : Term L → Term L → Formula L
  | rel : {k : ℕ} → L.Rel k → (Fin k → Term L) → Formula L
  | and : Formula L → Formula L → Formula L
  | or : Formula L → Formula L → Formula L
  | imp : Formula L → Formula L → Formula L
  | all : ℕ → Formula L → Formula L
  | ex : ℕ → Formula L → Formula L

def Formula.not (φ : Formula L) : Formula L := φ.imp .bot

/-- The variables of a term. -/
def Term.vars : Term L → Set ℕ
  | .var x => {x}
  | .app _ t => {x | ∃ i, x ∈ (t i).vars}

/-- The variables with a free occurrence. -/
def Formula.free : Formula L → Set ℕ
  | .bot => ∅
  | .eq s t => s.vars ∪ t.vars
  | .rel _ t => {x | ∃ i, x ∈ (t i).vars}
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.free ∪ ψ.free
  | .all x φ | .ex x φ => φ.free \ {x}

/-- A structure for a language on a set `M`. Nonemptiness is asked for where it is used. -/
structure Str (L : Language.{u, v}) (M : Type w) where
  fn : {k : ℕ} → L.Fn k → (Fin k → M) → M
  rel : {k : ℕ} → L.Rel k → Set (Fin k → M)

variable {M : Type w}

/-- The value of a term for an assignment. -/
def Term.value (S : Str L M) (a : ℕ → M) : Term L → M
  | .var x => a x
  | .app f t => S.fn f fun i => (t i).value S a

/-- The truth of a formula for an assignment. `Function.update a x m` is `a[x ↦ m]`. -/
def Formula.Holds (S : Str L M) : Formula L → (ℕ → M) → Prop
  | .bot, _ => False
  | .eq s t, a => s.value S a = t.value S a
  | .rel R t, a => (fun i => (t i).value S a) ∈ S.rel R
  | .and φ ψ, a => φ.Holds S a ∧ ψ.Holds S a
  | .or φ ψ, a => φ.Holds S a ∨ ψ.Holds S a
  | .imp φ ψ, a => φ.Holds S a → ψ.Holds S a
  | .all x φ, a => ∀ m : M, φ.Holds S (Function.update a x m)
  | .ex x φ, a => ∃ m : M, φ.Holds S (Function.update a x m)

/-- Replace the variable `x` by the term `t` in a term. -/
def Term.subst (x : ℕ) (t : Term L) : Term L → Term L
  | .var y => if y = x then t else .var y
  | .app f s => .app f fun i => Term.subst x t (s i)

/-- `φ[t/x]`: replace the free occurrences of `x`. -/
def Formula.subst (x : ℕ) (t : Term L) : Formula L → Formula L
  | .bot => .bot
  | .eq r s => .eq (Term.subst x t r) (Term.subst x t s)
  | .rel R s => .rel R fun i => Term.subst x t (s i)
  | .and φ ψ => .and (φ.subst x t) (ψ.subst x t)
  | .or φ ψ => .or (φ.subst x t) (ψ.subst x t)
  | .imp φ ψ => .imp (φ.subst x t) (ψ.subst x t)
  | .all y φ => if y = x then .all y φ else .all y (φ.subst x t)
  | .ex y φ => if y = x then .ex y φ else .ex y (φ.subst x t)

/-- `t` is free for `x` in `φ`: no free occurrence of `x` lies under a quantifier for a variable of `t`. -/
def Formula.FreeFor (x : ℕ) (t : Term L) : Formula L → Prop
  | .bot | .eq _ _ | .rel _ _ => True
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.FreeFor x t ∧ ψ.FreeFor x t
  | .all y φ | .ex y φ => x ∈ φ.free \ {y} → y ∉ t.vars ∧ φ.FreeFor x t

end Arche.Lessons.First.W1Sentences.Syntax

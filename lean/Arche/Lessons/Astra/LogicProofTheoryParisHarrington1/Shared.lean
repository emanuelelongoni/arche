import Arche.Lessons.OrdinalsAndArithmetic.GoodsteinFunction

noncomputable section
universe u v
namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.OrdinalsAndArithmetic.Shared

variable {X : Type u} {Y : Type v} {m n k : ℕ}

/-!
Interpret the repository's PA syntax in an arbitrary set. The only data
are the interpretations of the function symbols. In particular there is no
assumption of induction, or even an order, in the definition of a structure.
-/

abbrev Vec (X : Type u) (n : ℕ) := Fin n → X
abbrev V (n : ℕ) := Empty ⊕ Fin n
abbrev Term (n : ℕ) := Tm (V n)
abbrev Form (n : ℕ) := Fm Empty n

structure Str (X : Type u) where
  fn : ∀ {n}, Sym n → Vec X n → X

def standard : Str ℕ := ⟨fun f => f.ev⟩

namespace Str

variable (M : Str X)

def zero := M.fn .zero Fin.elim0
def succ (x : X) := M.fn .succ (fun _ => x)

def val (a : Vec X n) : Term n → X
  | .var (.inl p) => p.elim
  | .var (.inr i) => a i
  | .app f u => M.fn f (fun j => val a (u j))

def sat : {n : ℕ} → Vec X n → Form n → Prop
  | _, a, .eq s t => M.val a s = M.val a t
  | _, a, .ne s t => M.val a s ≠ M.val a t
  | _, a, .and A B => sat a A ∧ sat a B
  | _, a, .or A B => sat a A ∨ sat a B
  | _, a, .all A => ∀ x, sat (Fin.snoc a x) A
  | _, a, .ex A => ∃ x, sat (Fin.snoc a x) A

def trueIn (A : Form 0) := M.sat Fin.elim0 A
def Arithmetic := ∀ A : Form 0, standard.trueIn A → M.trueIn A
def ModelPA := ∀ A : Form 0, IsAxiom A → M.trueIn A

def Closed (S : Set X) := ∀ ⦃k⦄ (f : Sym k) (a : Vec X k), (∀ j, a j ∈ S) → M.fn f a ∈ S

def restrict {S : Set X} (c : M.Closed S) : Str S where
  fn f a := ⟨M.fn f (fun j => (a j).val), c f _ (fun j => (a j).property)⟩

end Str

/-- A symbol for each primitive recursive function of a finite tuple. -/
lemma symbol_exists {f : Vec ℕ n → ℕ} (p : Primrec f) : ∃ g : Sym n, ∀ a, g.ev a = f a := by
  obtain ⟨g,e⟩ := Arche.Lessons.OrdinalsAndArithmetic.GoodsteinFunction.symbol
    (Nat.Primrec'.of_prim (p.comp Primrec.vector_get'))
  refine ⟨g,fun a => ?_⟩
  have v := e (List.Vector.ofFn a)
  have eq : (List.Vector.ofFn a).get = a := by ext; simp
  rwa [eq] at v

def symbol {f : Vec ℕ n → ℕ} (p : Primrec f) := (symbol_exists p).choose
lemma symbol_ev {f : Vec ℕ n → ℕ} (p : Primrec f) (a : Vec ℕ n) :
    (symbol p).ev a = f a := (symbol_exists p).choose_spec a

lemma proj_pr (i : Fin n) : Primrec (fun a : Vec ℕ n => a i) :=
  Primrec.fin_app.comp .id (.const i)

def less : Sym 2 := symbol (f := fun a => (a 0 + 1) - a 1)
  (Primrec.nat_sub.comp (Primrec.succ.comp (proj_pr 0)) (proj_pr 1))

@[simp] lemma less_ev (x y : ℕ) : less.ev ![x,y] = 0 ↔ x < y := by
  rw [less,symbol_ev]
  exact Nat.sub_eq_zero_iff_le

def Str.lt (M : Str X) (x y : X) := M.fn less ![x,y] = M.zero

/-- A tuple of strictly increasing indices after i, including the empty tuple. -/
def Later (i : ℕ) (s : Vec ℕ n) := StrictMono s ∧ ∀ j, i < s j

def Str.Segment (M : Str X) (h : ℕ → X) : Set X := {x | ∃ i, M.lt x (h i)}

structure Sequence (M : Str X) (h : ℕ → X) : Prop where
  inc : ∀ ⦃i j⦄, i < j → M.lt (h i) (h j)
  start : ¬ M.lt (h 0) (M.succ (M.succ M.zero))
  same : ∀ ⦃n⦄ (g : Sym (n+1)) ⦃i⦄ (a b : Vec ℕ n) (x : X), M.lt x (h i) →
    Later i a → Later i b →
    (M.fn g (Fin.cons x (h ∘ a)) = M.zero ↔ M.fn g (Fin.cons x (h ∘ b)) = M.zero)

end Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared

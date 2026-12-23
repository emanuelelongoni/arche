import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic

/-!
# Modal formulas, frames and normal logics

The definitions of `logic.modal.frames` and `logic.modal.logics`, for formulas over any type of
variables. A frame is a relation `R : W → W → Prop` on a nonempty type, a model has in addition
`V : α → Set W`.
-/

namespace Arche.Lessons.Modal.Basic

universe u v

/-- Modal formulas over the variables `α`. -/
inductive Fm (α : Type u) : Type u where
  | var : α → Fm α
  | bot : Fm α
  | imp : Fm α → Fm α → Fm α
  | box : Fm α → Fm α
  deriving DecidableEq, Countable

namespace Fm
variable {α : Type u}

def neg (A : Fm α) : Fm α := imp A bot
def top : Fm α := neg bot
def or (A B : Fm α) : Fm α := imp (neg A) B
def and (A B : Fm α) : Fm α := neg (imp A (neg B))
def iff (A B : Fm α) : Fm α := and (imp A B) (imp B A)
def dia (A : Fm α) : Fm α := neg (box (neg A))

/-- The conjunction of a list; the empty conjunction is `top`. -/
def conj : List (Fm α) → Fm α
  | [] => top
  | A :: l => and A (conj l)

/-- The different parts of a formula, the formula included. -/
def parts [DecidableEq α] : Fm α → Finset (Fm α)
  | var p => {var p}
  | bot => {bot}
  | imp A B => insert (imp A B) (parts A ∪ parts B)
  | box A => insert (box A) (parts A)

end Fm
open Fm

variable {α : Type u} {W : Type v}

/-! ### Truth in models -/

/-- Truth at a state of the model `(W, R, V)`. -/
def Truth (R : W → W → Prop) (V : α → Set W) : W → Fm α → Prop
  | w, var p => w ∈ V p
  | _, bot => False
  | w, imp A B => Truth R V w A → Truth R V w B
  | w, box A => ∀ v, R w v → Truth R V v A

/-- Truth at all states of a model. -/
def TrueIn (R : W → W → Prop) (V : α → Set W) (A : Fm α) : Prop := ∀ w, Truth R V w A

/-- Validity in the frame `(W, R)`: truth in all models on it. -/
def Valid (R : W → W → Prop) (A : Fm α) : Prop := ∀ V : α → Set W, TrueIn R V A

section truth
variable (R : W → W → Prop) (V : α → Set W) (w : W) (A B : Fm α)
@[simp] lemma truth_var (p : α) : Truth R V w (var p) ↔ w ∈ V p := Iff.rfl
@[simp] lemma truth_bot : Truth R V w bot ↔ False := Iff.rfl
@[simp] lemma truth_imp : Truth R V w (imp A B) ↔ (Truth R V w A → Truth R V w B) := Iff.rfl
@[simp] lemma truth_box : Truth R V w (box A) ↔ ∀ v, R w v → Truth R V v A := Iff.rfl
@[simp] lemma truth_neg : Truth R V w (neg A) ↔ ¬ Truth R V w A := Iff.rfl
@[simp] lemma truth_top : Truth R V w (top : Fm α) := id
@[simp] lemma truth_or : Truth R V w (or A B) ↔ Truth R V w A ∨ Truth R V w B := by
  simp only [Fm.or, truth_imp, truth_neg]; tauto
@[simp] lemma truth_and : Truth R V w (and A B) ↔ Truth R V w A ∧ Truth R V w B := by
  simp only [Fm.and, truth_imp, truth_neg]; tauto
@[simp] lemma truth_iff : Truth R V w (iff A B) ↔ (Truth R V w A ↔ Truth R V w B) := by
  simp only [Fm.iff, truth_and, truth_imp]; tauto
@[simp] lemma truth_dia : Truth R V w (dia A) ↔ ∃ v, R w v ∧ Truth R V v A := by
  simp only [Fm.dia, truth_neg, truth_box]; push Not; rfl
@[simp] lemma truth_conj (l : List (Fm α)) :
    Truth R V w (conj l) ↔ ∀ A ∈ l, Truth R V w A := by
  induction l with
  | nil => simp [conj]
  | cons A l ih => simp [conj, ih]
end truth

/-! ### Tautologies -/

/-- The truth value for an assignment `e` to the variables and `b` to the formulas `box A`
(`b A` is the value of `box A`). -/
def eval (e : α → Prop) (b : Fm α → Prop) : Fm α → Prop
  | var p => e p
  | bot => False
  | imp A B => eval e b A → eval e b B
  | box A => b A

/-- A tautology is true for every assignment to variables and boxed formulas. -/
def Taut (A : Fm α) : Prop := ∀ e b, eval e b A

section eval
variable (e : α → Prop) (b : Fm α → Prop) (A B : Fm α)
@[simp] lemma eval_var (p : α) : eval e b (var p) ↔ e p := Iff.rfl
@[simp] lemma eval_bot : eval e b bot ↔ False := Iff.rfl
@[simp] lemma eval_imp : eval e b (imp A B) ↔ (eval e b A → eval e b B) := Iff.rfl
@[simp] lemma eval_box : eval e b (box A) ↔ b A := Iff.rfl
@[simp] lemma eval_neg : eval e b (neg A) ↔ ¬ eval e b A := Iff.rfl
@[simp] lemma eval_top : eval e b (top : Fm α) := id
@[simp] lemma eval_or : eval e b (or A B) ↔ eval e b A ∨ eval e b B := by
  simp only [Fm.or, eval_imp, eval_neg]; tauto
@[simp] lemma eval_and : eval e b (and A B) ↔ eval e b A ∧ eval e b B := by
  simp only [Fm.and, eval_imp, eval_neg]; tauto
@[simp] lemma eval_iff : eval e b (iff A B) ↔ (eval e b A ↔ eval e b B) := by
  simp only [Fm.iff, eval_and, eval_imp]; tauto
@[simp] lemma eval_conj (l : List (Fm α)) : eval e b (conj l) ↔ ∀ A ∈ l, eval e b A := by
  induction l with
  | nil => simp [conj]
  | cons A l ih => simp [conj, ih]
end eval

/-- The example of the atom: `box p ∨ ¬ box p` is a tautology. -/
lemma taut_example (p : α) : Taut (or (box (var p)) (neg (box (var p)))) := fun e b => by
  simp [em]

/-- Truth at a state respects `bot` and `imp`, so it is an assignment. -/
lemma eval_truth (R : W → W → Prop) (V : α → Set W) (w : W) (A : Fm α) :
    eval (fun p => w ∈ V p) (fun B => Truth R V w (box B)) A ↔ Truth R V w A := by
  induction A with
  | var | bot | box => rfl
  | imp A B i j => simp only [eval_imp, truth_imp, i, j]

lemma Taut.truth {A : Fm α} (h : Taut A) (R : W → W → Prop) (V : α → Set W) (w : W) :
    Truth R V w A := (eval_truth R V w A).mp (h _ _)

/-! ### Normal logics -/

/-- Normal logics. -/
structure IsNormal (L : Set (Fm α)) : Prop where
  taut : ∀ {A}, Taut A → A ∈ L
  axK : ∀ A B, imp (box (imp A B)) (imp (box A) (box B)) ∈ L
  mp : ∀ {A B}, A ∈ L → imp A B ∈ L → B ∈ L
  nec : ∀ {A}, A ∈ L → box A ∈ L

/-- An intersection of normal logics is a normal logic. -/
lemma isNormal_sInter (S : Set (Set (Fm α))) (h : ∀ L ∈ S, IsNormal L) : IsNormal (⋂₀ S) where
  taut t L m := (h L m).taut t
  axK A B L m := (h L m).axK A B
  mp a b L m := (h L m).mp (a L m) (b L m)
  nec a L m := (h L m).nec (a L m)

/-- The smallest normal logic that contains the formulas `X`. -/
def Least (X : Set (Fm α)) : Set (Fm α) := ⋂₀ {L | IsNormal L ∧ X ⊆ L}

lemma least_normal (X : Set (Fm α)) : IsNormal (Least X) := isNormal_sInter _ fun _ h => h.1
lemma subset_least (X : Set (Fm α)) : X ⊆ Least X := fun _ m _ h => h.2 m
lemma least_subset {X L : Set (Fm α)} (h : IsNormal L) (s : X ⊆ L) : Least X ⊆ L :=
  fun _ m => m L ⟨h, s⟩

/-- `K`, the smallest normal logic. -/
def K : Set (Fm α) := ⋂₀ {L | IsNormal L}
/-- `S4`, the smallest normal logic with `box A → A` and `box A → box box A`. -/
def S4 : Set (Fm α) :=
  Least ({F | ∃ A, F = imp (box A) A} ∪ {F | ∃ A, F = imp (box A) (box (box A))})
/-- `GL`, the smallest normal logic with `box (box A → A) → box A`. (The name `GL` is taken by
Mathlib's notation for the general linear group.) -/
def GLogic : Set (Fm α) := Least {F | ∃ A, F = imp (box (imp (box A) A)) (box A)}

lemma K_normal : IsNormal (K : Set (Fm α)) := isNormal_sInter _ fun _ h => h
lemma K_subset {L : Set (Fm α)} (h : IsNormal L) : K ⊆ L := fun _ m => m L h

lemma S4_normal : IsNormal (S4 : Set (Fm α)) := least_normal _
lemma S4_T (A : Fm α) : imp (box A) A ∈ (S4 : Set (Fm α)) := subset_least _ (.inl ⟨A, rfl⟩)
lemma S4_4 (A : Fm α) : imp (box A) (box (box A)) ∈ (S4 : Set (Fm α)) :=
  subset_least _ (.inr ⟨A, rfl⟩)
lemma S4_subset {L : Set (Fm α)} (h : IsNormal L) (t : ∀ A, imp (box A) A ∈ L)
    (f : ∀ A, imp (box A) (box (box A)) ∈ L) : S4 ⊆ L := by
  refine least_subset h ?_
  rintro _ (⟨A, rfl⟩ | ⟨A, rfl⟩)
  exacts [t A, f A]

lemma GL_normal : IsNormal (GLogic : Set (Fm α)) := least_normal _
lemma GL_loeb (A : Fm α) : imp (box (imp (box A) A)) (box A) ∈ (GLogic : Set (Fm α)) :=
  subset_least _ ⟨A, rfl⟩
lemma GL_subset {L : Set (Fm α)} (h : IsNormal L)
    (l : ∀ A, imp (box (imp (box A) A)) (box A) ∈ L) : GLogic ⊆ L := by
  refine least_subset h ?_
  rintro _ ⟨A, rfl⟩
  exact l A

/-! ### Three rules -/

namespace IsNormal
variable {L : Set (Fm α)} (h : IsNormal L) {A B C : Fm α}
include h

/-- The first rule: if `A₁, …, Aₘ ∈ L` and `A₁ → (A₂ → ⋯ (Aₘ → B))` is a tautology, then
`B ∈ L`. -/
lemma consequence (l : List (Fm α)) (m : ∀ A ∈ l, A ∈ L) (t : Taut (l.foldr imp B)) :
    B ∈ L := by
  have key : ∀ l : List (Fm α), (∀ A ∈ l, A ∈ L) → l.foldr imp B ∈ L → B ∈ L := by
    intro l
    induction l with
    | nil => exact fun _ k => k
    | cons A l ih =>
      intro m k
      exact ih (fun X x => m X (List.mem_cons_of_mem _ x)) (h.mp (m A List.mem_cons_self) k)
  exact key l m (h.taut t)

/-- The first rule, with the tautology in terms of assignments. -/
lemma cons (l : List (Fm α)) (m : ∀ A ∈ l, A ∈ L)
    (t : ∀ e b, (∀ A ∈ l, eval e b A) → eval e b B) : B ∈ L := by
  refine h.consequence l m fun e b => ?_
  have : ∀ l : List (Fm α), ((∀ A ∈ l, eval e b A) → eval e b B) → eval e b (l.foldr imp B) := by
    intro l
    induction l with
    | nil => intro k; exact k (by simp)
    | cons A l ih =>
      intro k a
      exact ih fun r => k (by simpa using ⟨a, r⟩)
  exact this l (t e b)

lemma cons1 (a : A ∈ L) (t : ∀ e b, eval e b A → eval e b B) : B ∈ L :=
  h.cons [A] (by simpa using a) fun e b k => t e b (by simpa using k)
lemma cons2 (a : A ∈ L) (b : B ∈ L) (t : ∀ e b, eval e b A → eval e b B → eval e b C) :
    C ∈ L :=
  h.cons [A, B] (by simpa using ⟨a, b⟩) fun e b k => t e b (k A (by simp)) (k B (by simp))
lemma trans (a : imp A B ∈ L) (b : imp B C ∈ L) : imp A C ∈ L :=
  h.cons2 a b fun _ _ x y z => y (x z)

/-- The second rule. -/
lemma box_mono (a : imp A B ∈ L) : imp (box A) (box B) ∈ L := h.mp (h.nec a) (h.axK A B)

/-- The third rule. -/
lemma box_and (A B : Fm α) : imp (and (box A) (box B)) (box (and A B)) ∈ L := by
  have a : imp A (imp B (and A B)) ∈ L := h.taut fun e b => by simp; tauto
  refine h.cons2 (h.box_mono a) (h.axK B (and A B)) fun e b x y => ?_
  simp only [eval_imp, eval_and, eval_box] at *
  tauto

lemma box_top : box (top : Fm α) ∈ L := h.nec (h.taut fun e b => eval_top e b)

/-- The third rule for a finite conjunction. -/
lemma box_conj (l : List (Fm α)) : imp (conj (l.map box)) (box (conj l)) ∈ L := by
  induction l with
  | nil => exact h.cons1 h.box_top fun _ _ x _ => x
  | cons A l ih =>
    refine h.cons2 ih (h.box_and A (conj l)) fun e b x y => ?_
    simp only [List.map_cons, conj, eval_imp, eval_and] at *
    tauto

end IsNormal

/-! ### The formulas of a model and of a frame -/

/-- The formulas that are true in a given model form a normal logic. -/
lemma trueIn_normal (R : W → W → Prop) (V : α → Set W) : IsNormal {A | TrueIn R V A} where
  taut t w := t.truth R V w
  axK _ _ _ x y v r := x v r (y v r)
  mp a b w := b w (a w)
  nec a _ v _ := a v

/-- The formulas that are valid in a given frame form a normal logic. -/
lemma valid_normal (R : W → W → Prop) : IsNormal {A : Fm α | Valid R A} where
  taut t V := (trueIn_normal R V).taut t
  axK A B V := (trueIn_normal R V).axK A B
  mp a b V := (trueIn_normal R V).mp (a V) (b V)
  nec a V := (trueIn_normal R V).nec (a V)

/-! ### Parts -/

/-- Closed under parts: with `A → B` also `A` and `B`, with `box A` also `A`. -/
structure Closed (Φ : Finset (Fm α)) : Prop where
  imp : ∀ {A B}, imp A B ∈ Φ → A ∈ Φ ∧ B ∈ Φ
  box : ∀ {A}, box A ∈ Φ → A ∈ Φ

section parts
variable [DecidableEq α]
lemma self_mem_parts (A : Fm α) : A ∈ parts A := by cases A <;> simp [parts]
lemma parts_closed (A : Fm α) : Closed (parts A) := by
  constructor
  · intro B C m
    induction A with
    | var | bot => simp [parts] at m
    | imp X Y i j =>
      simp only [parts, Finset.mem_insert, Finset.mem_union, Fm.imp.injEq] at m ⊢
      rcases m with ⟨rfl, rfl⟩ | m | m
      · simp [self_mem_parts]
      · have := i m; tauto
      · have := j m; tauto
    | box X i =>
      simp only [parts, Finset.mem_insert, reduceCtorEq, false_or] at m ⊢
      have := i m; tauto
  · intro B m
    induction A with
    | var | bot => simp [parts] at m
    | imp X Y i j =>
      simp only [parts, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or] at m ⊢
      rcases m with m | m
      · have := i m; tauto
      · have := j m; tauto
    | box X i =>
      simp only [parts, Finset.mem_insert, Fm.box.injEq] at m ⊢
      rcases m with rfl | m
      · simp [self_mem_parts]
      · have := i m; tauto
end parts

end Arche.Lessons.Modal.Basic

import Arche.Lessons.Next.N8Truth.RulesOnly
import Mathlib.Tactic

/-!
# A nameless somebody, and a silence

Certificate for `logic.truth.false-names-suffice.witness`. The structure of the refuted claim is
`RulesOnly.names`, which is defined for every set of sentences.
-/

namespace Arche.Lessons.Next.N8Truth.Nameless

open Arche.Lessons.First.W1Sentences Syntax Rules Lists RulesOnly

/-! ### Languages with constants and one relation symbol -/

/-- A constant for each element of `C`, and no other function symbol. -/
inductive Const (C : Type) : ℕ → Type
  | const : C → Const C 0

/-- One relation symbol `P` with one place. -/
inductive PRel : ℕ → Type
  | P : PRel 1

def Lang (C : Type) : Language.{0, 0} := ⟨Const C, PRel⟩

variable {C : Type}

def name (c : C) : Term (Lang C) := .app (Const.const c) ![]
def P (t : Term (Lang C)) : Formula (Lang C) := .rel PRel.P ![t]

/-- A set with a value for each constant and a subset for `P`. -/
def str {M : Type} (f : C → M) (Q : Set M) : Str (Lang C) M where
  fn
    | .const c => fun _ => f c
  rel
    | .P => {m | m 0 ∈ Q}

theorem P_eq (t : Term (Lang C)) : P t = .rel PRel.P fun _ => t :=
  congrArg (Formula.rel (L := Lang C) PRel.P)
    (show ![t] = fun _ : Fin 1 => t from funext fun i => by rw [Subsingleton.elim i 0]; rfl)

theorem holds_name {M : Type} (f : C → M) (Q : Set M) (c : C) (a : ℕ → M) :
    (P (name c)).Holds (str f Q) a ↔ f c ∈ Q := Iff.rfl

theorem free_name (c : C) : (P (name c)).free = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨i, hi⟩ => by
    rw [Subsingleton.elim i 0] at hi
    obtain ⟨j, -⟩ := hi
    exact j.elim0

theorem free_ex : (Formula.ex 0 (P (.var 0) : Formula (Lang C))).free = ∅ :=
  Set.eq_empty_of_forall_notMem fun z ⟨⟨i, hi⟩, h⟩ => by
    rw [Subsingleton.elim i 0] at hi
    exact h hi

/-- The only terms without variables are the constants. -/
theorem closed_term (t : Closed (Lang C)) : ∃ c, t.1 = name c := by
  obtain ⟨t, ht⟩ := t
  cases t with
  | var x => exact absurd ht (Set.singleton_nonempty x).ne_empty
  | app f t =>
    cases f with
    | const c => exact ⟨c, congrArg (Term.app _) (funext fun i => i.elim0)⟩

/-- In the structure of names a constant has `P` only if this is derivable. -/
theorem names_P {T : Set (Formula (Lang C))} (hT : Sentences T) (c : C) (a : ℕ → Names hT) :
    (P (name c)).Holds (names hT) a ↔ Derives T (P (name c)) :=
  names_atom hT (A := P (name c)) trivial (free_name c) a

/-- A set of sentences with a model is consistent. -/
theorem consistent_of_model {L : Language.{0, 0}} {T : Set (Formula L)} {M : Type} [Nonempty M]
    {S : Str L M} (h : IsModel S T) : Consistent T :=
  fun d => derives_sound d h fun _ => Classical.arbitrary M

/-! ### Step 1: somebody without a name -/

/-- `¬ P(c)` and `∃ x, P(x)`. -/
def somebody : Set (Formula (Lang Unit)) := {(P (name ())).not, .ex 0 (P (.var 0))}

theorem somebody_sentences : Sentences somebody := by
  rintro φ (rfl | rfl)
  · exact Set.union_empty_iff.2 ⟨free_name (), rfl⟩
  · exact free_ex

/-- The elements are `false`, the value of `c`, and `true`, which has `P`. -/
theorem somebody_model : IsModel (str (fun _ : Unit => false) {true}) somebody := by
  rintro φ (rfl | rfl) a
  · exact fun h => Bool.false_ne_true h
  · exact ⟨true, rfl⟩

theorem c_not_derivable : ¬ Derives somebody (P (name ())) := fun d =>
  Bool.false_ne_true (derives_sound d somebody_model fun _ => false)

theorem nobody (a : ℕ → Names somebody_sentences) :
    ¬ (Formula.ex 0 (P (.var 0))).Holds (names somebody_sentences) a := by
  rintro ⟨m, hm⟩
  obtain ⟨t, rfl⟩ := cls_surj _ m
  have h1 : (fun _ : Fin 1 => cls somebody_sentences t) ∈ (names somebody_sentences).rel PRel.P := by
    rw [P_eq] at hm
    simpa [Formula.Holds, Term.value] using hm
  have h2 := (names_rel somebody_sentences PRel.P fun _ => t).1 h1
  obtain ⟨c, hc⟩ := closed_term t
  refine c_not_derivable ?_
  rw [P_eq, ← hc]
  exact h2

/-! ### Step 2: one of two, but which? -/

/-- `P(a) ∨ P(b)`; the constant `a` is `true` and `b` is `false`. -/
def oneOfTwo : Set (Formula (Lang Bool)) := {(P (name true)).or (P (name false))}

theorem oneOfTwo_sentences : Sentences oneOfTwo := by
  rintro φ rfl
  exact Set.union_empty_iff.2 ⟨free_name _, free_name _⟩

/-- In the first model only `a` has `P`, in the second only `b`. -/
theorem only_a : IsModel (str (id : Bool → Bool) {true}) oneOfTwo := by
  rintro φ rfl a
  exact Or.inl rfl
theorem only_b : IsModel (str (id : Bool → Bool) {false}) oneOfTwo := by
  rintro φ rfl a
  exact Or.inr rfl

theorem neither : ¬ Derives oneOfTwo (P (name true)) ∧ ¬ Derives oneOfTwo (P (name false)) :=
  ⟨fun d => Bool.false_ne_true (derives_sound d only_b fun _ => false).symm,
    fun d => Bool.false_ne_true (derives_sound d only_a fun _ => false)⟩

theorem silence (a : ℕ → Names oneOfTwo_sentences) :
    ¬ ((P (name true)).or (P (name false))).Holds (names oneOfTwo_sentences) a :=
  fun h => h.elim (fun h => neither.1 ((names_P _ _ a).1 h)) fun h => neither.2 ((names_P _ _ a).1 h)

/-- **logic.truth.false-names-suffice.witness.** Step 1: `T = {¬ P(c), ∃ x, P(x)}` is consistent, `P(c)` is
not derivable, `c` is the only closed term, and `∃ x, P(x)` is false in the structure of names. Step 2:
`T = {P(a) ∨ P(b)}` is consistent, neither `P(a)` nor `P(b)` is derivable, and `P(a) ∨ P(b)` is false in the
structure of names. So the claim is false. Step 3: for sentences `∀ x₁ … ∀ x_m, s = t` the claim holds. -/
theorem names_do_not_suffice :
    (Consistent somebody ∧ ¬ Derives somebody (P (name ())) ∧
      (∀ t : Closed (Lang Unit), t.1 = name ()) ∧
      ∀ a, ¬ (Formula.ex 0 (P (.var 0))).Holds (names somebody_sentences) a) ∧
    (Consistent oneOfTwo ∧ ¬ Derives oneOfTwo (P (name true)) ∧ ¬ Derives oneOfTwo (P (name false)) ∧
      ∀ a, ¬ ((P (name true)).or (P (name false))).Holds (names oneOfTwo_sentences) a) ∧
    (¬ ∀ (L : Language.{0, 0}) (T : Set (Formula L)) (hT : Sentences T), Nonempty (L.Fn 0) →
      Consistent T → IsModel (names hT) T) ∧
    ∀ (L : Language.{0, 0}) (T : Set (Formula L)) (hT : Sentences T), Nonempty (L.Fn 0) →
      (∀ φ ∈ T, ∃ (l : List ℕ) (s t : Term L), φ = alls l (.eq s t)) → IsModel (names hT) T := by
  refine ⟨⟨consistent_of_model somebody_model, c_not_derivable, fun t => ?_, nobody⟩,
    ⟨consistent_of_model only_a, neither.1, neither.2, silence⟩, fun h => ?_,
    fun L T hT _ h => names_model hT fun φ hφ => ?_⟩
  · obtain ⟨c, hc⟩ := closed_term t
    exact hc
  · exact nobody (fun _ => cls _ ⟨name (), closed_app _ fun i => i.elim0⟩)
      (h _ _ somebody_sentences ⟨Const.const ()⟩ (consistent_of_model somebody_model) _
        (Or.inr rfl) _)
  · obtain ⟨l, s, t, e⟩ := h φ hφ
    exact ⟨hT φ hφ, l, _, ⟨[], .eq s t, by simp, trivial, rfl⟩, e⟩

end Arche.Lessons.Next.N8Truth.Nameless

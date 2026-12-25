import Arche.Lessons.First.W1Sentences.Semantics
import Mathlib.Tactic

/-!
# Derivations and their soundness

The rules of `logic.sentences.rules`, and certificates for `logic.sentences.soundness.proof`,
`logic.sentences.false-generalise.witness`, `x.logic.sentences.derivable.solution` and
`logic.sentences.eg-derivation`.
-/

namespace Arche.Lessons.First.W1Sentences.Rules

open Syntax
open scoped Classical

universe u v w

variable {L : Language.{u, v}}

/-- `Γ ⊢ φ` with a finite set `Γ` of assumptions: exactly the rules of `logic.sentences.rules`. -/
inductive Derivable : Finset (Formula L) → Formula L → Prop
  | assumption {Γ : Finset (Formula L)} {φ : Formula L} : φ ∈ Γ → Derivable Γ φ
  | and_intro {Γ : Finset (Formula L)} {φ ψ : Formula L} :
      Derivable Γ φ → Derivable Γ ψ → Derivable Γ (φ.and ψ)
  | and_left {Γ : Finset (Formula L)} {φ ψ : Formula L} : Derivable Γ (φ.and ψ) → Derivable Γ φ
  | and_right {Γ : Finset (Formula L)} {φ ψ : Formula L} : Derivable Γ (φ.and ψ) → Derivable Γ ψ
  | or_left {Γ : Finset (Formula L)} {φ ψ : Formula L} : Derivable Γ φ → Derivable Γ (φ.or ψ)
  | or_right {Γ : Finset (Formula L)} {φ ψ : Formula L} : Derivable Γ φ → Derivable Γ (ψ.or φ)
  | cases {Γ : Finset (Formula L)} {φ ψ χ : Formula L} :
      Derivable Γ (φ.or ψ) → Derivable (insert φ Γ) χ → Derivable (insert ψ Γ) χ →
      Derivable Γ χ
  | imp_intro {Γ : Finset (Formula L)} {φ ψ : Formula L} : Derivable (insert φ Γ) ψ → Derivable Γ (φ.imp ψ)
  | imp_elim {Γ : Finset (Formula L)} {φ ψ : Formula L} :
      Derivable Γ (φ.imp ψ) → Derivable Γ φ → Derivable Γ ψ
  | contradiction {Γ : Finset (Formula L)} {φ : Formula L} : Derivable (insert φ.not Γ) .bot → Derivable Γ φ
  | all_intro {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} :
      (∀ γ ∈ Γ, x ∉ γ.free) → Derivable Γ φ → Derivable Γ (.all x φ)
  | all_elim {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} {t : Term L} :
      φ.FreeFor x t → Derivable Γ (.all x φ) → Derivable Γ (φ.subst x t)
  | ex_intro {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} {t : Term L} :
      φ.FreeFor x t → Derivable Γ (φ.subst x t) → Derivable Γ (.ex x φ)
  | ex_elim {Γ : Finset (Formula L)} {φ χ : Formula L} {x : ℕ} :
      (∀ γ ∈ Γ, x ∉ γ.free) → x ∉ χ.free → Derivable Γ (.ex x φ) →
      Derivable (insert φ Γ) χ → Derivable Γ χ
  | eq_refl {Γ : Finset (Formula L)} {t : Term L} : Derivable Γ (.eq t t)
  | eq_elim {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} {s t : Term L} :
      φ.FreeFor x s → φ.FreeFor x t → Derivable Γ (.eq s t) →
      Derivable Γ (φ.subst x s) → Derivable Γ (φ.subst x t)

/-- The short derivation at the end of `logic.sentences.rules`: `¬¬φ ⊢ φ`. -/
theorem not_not (φ : Formula L) : Derivable {φ.not.not} φ := by
  have h1 : Derivable {φ.not, φ.not.not} φ.not.not := .assumption (by simp)
  have h2 : Derivable {φ.not, φ.not.not} φ.not := .assumption (by simp)
  have h3 : Derivable {φ.not, φ.not.not} .bot := .imp_elim h1 h2
  exact .contradiction h3

/-! ### Soundness -/

/-- The line `Γ ⊢ φ` is correct: `φ` is true wherever all formulas of `Γ` are. -/
def Correct (Γ : Finset (Formula L)) (φ : Formula L) : Prop :=
  ∀ (M : Type w) [Nonempty M] (S : Str L M) (a : ℕ → M), (∀ γ ∈ Γ, γ.Holds S a) → φ.Holds S a

section Steps
variable {Γ : Finset (Formula L)} {φ ψ χ : Formula L} {x : ℕ} {s t : Term L}

/-- All of `Γ, φ` is true if all of `Γ` and `φ` are. -/
private theorem holds_insert {M : Type w} {S : Str L M} {a : ℕ → M}
    (hΓ : ∀ γ ∈ Γ, γ.Holds S a) (hφ : φ.Holds S a) : ∀ γ ∈ insert φ Γ, γ.Holds S a := by
  intro γ hγ
  rcases Finset.mem_insert.1 hγ with rfl | h
  · exact hφ
  · exact hΓ γ h

/-- Step 1, assumptions. -/
theorem correct_assumption (h : φ ∈ Γ) : Correct.{u, v, w} Γ φ := fun _ _ _ _ hΓ => hΓ φ h

/-- Step 1, and. -/
theorem correct_and :
    (Correct.{u, v, w} Γ φ → Correct.{u, v, w} Γ ψ → Correct.{u, v, w} Γ (φ.and ψ)) ∧
    (Correct.{u, v, w} Γ (φ.and ψ) → Correct.{u, v, w} Γ φ ∧ Correct.{u, v, w} Γ ψ) :=
  ⟨fun h k M _ S a hΓ => ⟨h M S a hΓ, k M S a hΓ⟩,
    fun h => ⟨fun M _ S a hΓ => (h M S a hΓ).1, fun M _ S a hΓ => (h M S a hΓ).2⟩⟩

/-- Step 1, the first rules for or. -/
theorem correct_or (h : Correct.{u, v, w} Γ φ) :
    Correct.{u, v, w} Γ (φ.or ψ) ∧ Correct.{u, v, w} Γ (ψ.or φ) :=
  ⟨fun M _ S a hΓ => Or.inl (h M S a hΓ), fun M _ S a hΓ => Or.inr (h M S a hΓ)⟩

/-- Step 1, proof by cases. -/
theorem correct_cases (h : Correct.{u, v, w} Γ (φ.or ψ)) (h₁ : Correct.{u, v, w} (insert φ Γ) χ)
    (h₂ : Correct.{u, v, w} (insert ψ Γ) χ) : Correct.{u, v, w} Γ χ := by
  intro M _ S a hΓ
  rcases h M S a hΓ with hφ | hψ
  · exact h₁ M S a (holds_insert hΓ hφ)
  · exact h₂ M S a (holds_insert hΓ hψ)

/-- Step 1, if. -/
theorem correct_imp_intro (h : Correct.{u, v, w} (insert φ Γ) ψ) :
    Correct.{u, v, w} Γ (φ.imp ψ) :=
  fun M _ S a hΓ hφ => h M S a (holds_insert hΓ hφ)

theorem correct_imp_elim (h : Correct.{u, v, w} Γ (φ.imp ψ)) (k : Correct.{u, v, w} Γ φ) :
    Correct.{u, v, w} Γ ψ :=
  fun M _ S a hΓ => h M S a hΓ (k M S a hΓ)

/-- Step 2, contradiction. -/
theorem correct_contradiction (h : Correct.{u, v, w} (insert φ.not Γ) .bot) :
    Correct.{u, v, w} Γ φ := by
  intro M _ S a hΓ
  by_contra hφ
  have hn : φ.not.Holds S a := fun k => hφ k
  exact h M S a (holds_insert hΓ hn)

/-- A formula in which `x` is not free does not notice a change of the value of `x`. -/
private theorem holds_update {M : Type w} (S : Str L M) (a : ℕ → M) (hx : x ∉ φ.free) (m : M) :
    φ.Holds S (Function.update a x m) ↔ φ.Holds S a :=
  Semantics.free_variables S φ fun _ hy => Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _

/-- Assumptions in which `x` is not free stay true when the value of `x` is changed. -/
private theorem assumptions_update {M : Type w} {S : Str L M} {a : ℕ → M}
    (hx : ∀ γ ∈ Γ, x ∉ γ.free) (hΓ : ∀ γ ∈ Γ, γ.Holds S a) (m : M) :
    ∀ γ ∈ Γ, γ.Holds S (Function.update a x m) :=
  fun γ hγ => (holds_update S a (hx γ hγ) m).2 (hΓ γ hγ)

/-- Step 3, the first rule for every. -/
theorem correct_all_intro (hx : ∀ γ ∈ Γ, x ∉ γ.free) (h : Correct.{u, v, w} Γ φ) :
    Correct.{u, v, w} Γ (.all x φ) :=
  fun M _ S a hΓ m => h M S (Function.update a x m) (assumptions_update hx hΓ m)

/-- Step 3, the second rule for every. -/
theorem correct_all_elim (ht : φ.FreeFor x t) (h : Correct.{u, v, w} Γ (.all x φ)) :
    Correct.{u, v, w} Γ (φ.subst x t) :=
  fun M _ S a hΓ => (Semantics.substitution S φ x t ht a).2 (h M S a hΓ (t.value S a))

/-- Step 4, the first rule for some. -/
theorem correct_ex_intro (ht : φ.FreeFor x t) (h : Correct.{u, v, w} Γ (φ.subst x t)) :
    Correct.{u, v, w} Γ (.ex x φ) :=
  fun M _ S a hΓ => ⟨t.value S a, (Semantics.substitution S φ x t ht a).1 (h M S a hΓ)⟩

/-- Step 4, the second rule for some. -/
theorem correct_ex_elim (hx : ∀ γ ∈ Γ, x ∉ γ.free) (hχ : x ∉ χ.free)
    (h : Correct.{u, v, w} Γ (.ex x φ)) (k : Correct.{u, v, w} (insert φ Γ) χ) :
    Correct.{u, v, w} Γ χ := by
  intro M _ S a hΓ
  obtain ⟨m, hm⟩ := h M S a hΓ
  have hb : χ.Holds S (Function.update a x m) :=
    k M S _ (holds_insert (assumptions_update hx hΓ m) hm)
  exact (holds_update S a hχ m).1 hb

/-- Step 5, equality. -/
theorem correct_eq_refl : Correct.{u, v, w} Γ (.eq t t) := fun _ _ _ _ _ => rfl

theorem correct_eq_elim (hs : φ.FreeFor x s) (ht : φ.FreeFor x t)
    (h : Correct.{u, v, w} Γ (.eq s t)) (k : Correct.{u, v, w} Γ (φ.subst x s)) :
    Correct.{u, v, w} Γ (φ.subst x t) := by
  intro M _ S a hΓ
  have e : s.value S a = t.value S a := h M S a hΓ
  have h1 : φ.Holds S (Function.update a x (s.value S a)) := (Semantics.substitution S φ x s hs a).1 (k M S a hΓ)
  rw [e] at h1
  exact (Semantics.substitution S φ x t ht a).2 h1

/-- Step 6: every derivable line is correct. -/
theorem correct_of_derivable (h : Derivable Γ φ) : Correct.{u, v, w} Γ φ := by
  induction h with
  | assumption h => exact correct_assumption h
  | and_intro _ _ h k => exact correct_and.1 h k
  | and_left _ h => exact (correct_and.2 h).1
  | and_right _ h => exact (correct_and.2 h).2
  | or_left _ h => exact (correct_or h).1
  | or_right _ h => exact (correct_or h).2
  | cases _ _ _ h h₁ h₂ => exact correct_cases h h₁ h₂
  | imp_intro _ h => exact correct_imp_intro h
  | imp_elim _ _ h k => exact correct_imp_elim h k
  | contradiction _ h => exact correct_contradiction h
  | all_intro hx _ h => exact correct_all_intro hx h
  | all_elim ht _ h => exact correct_all_elim ht h
  | ex_intro ht _ h => exact correct_ex_intro ht h
  | ex_elim hx hχ _ _ h k => exact correct_ex_elim hx hχ h k
  | eq_refl => exact correct_eq_refl
  | eq_elim hs ht _ _ h k => exact correct_eq_elim hs ht h k

end Steps

/-- A structure with a single element. -/
def onePoint (L : Language.{u, v}) : Str L Unit where
  fn _ _ := ()
  rel _ := ∅

/-- Certifies `logic.sentences.soundness.proof`. What is derived from `Γ` is true in every structure and
for every assignment for which `Γ` is true; a sentence derived without assumptions is true in every
structure; `⊥` is not derivable without assumptions; and one structure in which `Γ` is true and `φ` is
false shows that `φ` is not derivable from `Γ`. -/
theorem soundness (L : Language.{u, v}) :
    (∀ (Γ : Finset (Formula L)) (φ : Formula L), Derivable Γ φ →
      ∀ (M : Type w) [Nonempty M] (S : Str L M) (a : ℕ → M),
        (∀ γ ∈ Γ, γ.Holds S a) → φ.Holds S a) ∧
    (∀ φ : Formula L, φ.free = ∅ → Derivable ∅ φ →
      ∀ (M : Type w) [Nonempty M] (S : Str L M) (a : ℕ → M), φ.Holds S a) ∧
    ¬ Derivable (∅ : Finset (Formula L)) .bot ∧
    (∀ (Γ : Finset (Formula L)) (φ : Formula L) (M : Type w) [Nonempty M] (S : Str L M) (a : ℕ → M),
      (∀ γ ∈ Γ, γ.Holds S a) → ¬ φ.Holds S a → ¬ Derivable Γ φ) := by
  refine ⟨fun Γ φ h => correct_of_derivable h, fun φ _ h M _ S a => ?_, fun h => ?_,
    fun Γ φ M _ S a hΓ hφ h => hφ (correct_of_derivable h M S a hΓ)⟩
  · exact correct_of_derivable h M S a (by simp)
  · exact correct_of_derivable h Unit (onePoint L) (fun _ => ()) (by simp)

/-! ### Generalising without the condition -/

/-- The rules with the condition on the assumptions removed from the first rule for *every*, and nothing
else changed. -/
inductive Careless : Finset (Formula L) → Formula L → Prop
  | assumption {Γ : Finset (Formula L)} {φ : Formula L} : φ ∈ Γ → Careless Γ φ
  | and_intro {Γ : Finset (Formula L)} {φ ψ : Formula L} :
      Careless Γ φ → Careless Γ ψ → Careless Γ (φ.and ψ)
  | and_left {Γ : Finset (Formula L)} {φ ψ : Formula L} : Careless Γ (φ.and ψ) → Careless Γ φ
  | and_right {Γ : Finset (Formula L)} {φ ψ : Formula L} : Careless Γ (φ.and ψ) → Careless Γ ψ
  | or_left {Γ : Finset (Formula L)} {φ ψ : Formula L} : Careless Γ φ → Careless Γ (φ.or ψ)
  | or_right {Γ : Finset (Formula L)} {φ ψ : Formula L} : Careless Γ φ → Careless Γ (ψ.or φ)
  | cases {Γ : Finset (Formula L)} {φ ψ χ : Formula L} :
      Careless Γ (φ.or ψ) → Careless (insert φ Γ) χ → Careless (insert ψ Γ) χ →
      Careless Γ χ
  | imp_intro {Γ : Finset (Formula L)} {φ ψ : Formula L} : Careless (insert φ Γ) ψ → Careless Γ (φ.imp ψ)
  | imp_elim {Γ : Finset (Formula L)} {φ ψ : Formula L} : Careless Γ (φ.imp ψ) → Careless Γ φ → Careless Γ ψ
  | contradiction {Γ : Finset (Formula L)} {φ : Formula L} : Careless (insert φ.not Γ) .bot → Careless Γ φ
  | all_intro {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} : Careless Γ φ → Careless Γ (.all x φ)
  | all_elim {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} {t : Term L} :
      φ.FreeFor x t → Careless Γ (.all x φ) → Careless Γ (φ.subst x t)
  | ex_intro {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} {t : Term L} :
      φ.FreeFor x t → Careless Γ (φ.subst x t) → Careless Γ (.ex x φ)
  | ex_elim {Γ : Finset (Formula L)} {φ χ : Formula L} {x : ℕ} :
      (∀ γ ∈ Γ, x ∉ γ.free) → x ∉ χ.free → Careless Γ (.ex x φ) →
      Careless (insert φ Γ) χ → Careless Γ χ
  | eq_refl {Γ : Finset (Formula L)} {t : Term L} : Careless Γ (.eq t t)
  | eq_elim {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ} {s t : Term L} :
      φ.FreeFor x s → φ.FreeFor x t → Careless Γ (.eq s t) →
      Careless Γ (φ.subst x s) → Careless Γ (φ.subst x t)

/-- Every derivation is also one by the careless rules. -/
theorem careless_of_derivable {Γ : Finset (Formula L)} {φ : Formula L} (h : Derivable Γ φ) :
    Careless Γ φ := by
  induction h with
  | assumption h => exact .assumption h
  | and_intro _ _ h k => exact .and_intro h k
  | and_left _ h => exact .and_left h
  | and_right _ h => exact .and_right h
  | or_left _ h => exact .or_left h
  | or_right _ h => exact .or_right h
  | cases _ _ _ h h₁ h₂ => exact .cases h h₁ h₂
  | imp_intro _ h => exact .imp_intro h
  | imp_elim _ _ h k => exact .imp_elim h k
  | contradiction _ h => exact .contradiction h
  | all_intro _ _ h => exact .all_intro h
  | all_elim ht _ h => exact .all_elim ht h
  | ex_intro ht _ h => exact .ex_intro ht h
  | ex_elim hx hχ _ _ h k => exact .ex_elim hx hχ h k
  | eq_refl => exact .eq_refl
  | eq_elim hs ht _ _ h k => exact .eq_elim hs ht h k

/-- A language with one constant `0` and nothing else. -/
def zeroLanguage : Language.{0, 0} where
  Fn k := PLift (k = 0)
  Rel _ := Empty

/-- The constant `0`. -/
def zero : Term zeroLanguage := .app (k := 0) ⟨rfl⟩ Fin.elim0

/-- The formula `x = 0`; the variable `x` is number `0`. -/
def xIsZero : Formula zeroLanguage := .eq (.var 0) zero

/-- A set with a zero as a structure for this language. -/
def withZero (M : Type) [Zero M] : Str zeroLanguage M where
  fn _ _ := 0
  rel R := R.elim

/-- The derivation of the witness, line by line. -/
theorem careless_derivation :
    Careless {xIsZero} (.all 0 xIsZero) ∧ Careless ∅ (.all 0 xIsZero) := by
  have l1 : Careless {xIsZero} xIsZero := .assumption (by simp)
  have l2 : Careless {xIsZero} (.all 0 xIsZero) := .all_intro l1
  have l3 : Careless ∅ (xIsZero.imp (.all 0 xIsZero)) := .imp_intro (by simpa using l2)
  have l4 : Careless ∅ (.all 0 (xIsZero.imp (.all 0 xIsZero))) := .all_intro l3
  have free : (xIsZero.imp (.all 0 xIsZero)).FreeFor 0 zero := by
    simp [xIsZero, Formula.FreeFor]
  have l5 : Careless ∅ ((Formula.eq zero zero).imp (.all 0 xIsZero)) := by
    have h := Careless.all_elim free l4
    have hz : Term.subst 0 zero zero = zero := by
      simp only [zero, Term.subst]
      congr 1
      exact funext fun i => i.elim0
    simpa [xIsZero, Formula.subst, Term.subst, hz] using h
  exact ⟨l2, .imp_elim l5 .eq_refl⟩

/-- Certifies `logic.sentences.false-generalise.witness`. Here `φ` is `x = 0`.
The passage from `φ` to `∀ x φ` under arbitrary assumptions is not a derived rule, and it does not lead
from correct lines to correct lines. If it were added, `∀ x, x = 0` would be derivable from `x = 0` and
then without assumptions, which is false in the integers. In a structure with the elements `0` and `1` the
assumption is true for `x = 0` only, and the conclusion is false. -/
theorem false_generalise :
    (¬ ∀ (Γ : Finset (Formula zeroLanguage)) (φ : Formula zeroLanguage) (x : ℕ),
      Derivable Γ φ → Derivable Γ (.all x φ)) ∧
    (¬ ∀ (Γ : Finset (Formula zeroLanguage)) (φ : Formula zeroLanguage) (x : ℕ),
      Correct.{0, 0, 0} Γ φ → Correct.{0, 0, 0} Γ (.all x φ)) ∧
    Careless {xIsZero} (.all 0 xIsZero) ∧
    Careless ∅ (.all 0 xIsZero) ∧
    (∀ a : ℕ → ℤ, ¬ (Formula.all 0 xIsZero).Holds (withZero ℤ) a) ∧
    (∀ a : ℕ → Fin 2, xIsZero.Holds (withZero (Fin 2)) a ↔ a 0 = 0) ∧
    (∀ a : ℕ → Fin 2, ¬ (Formula.all 0 xIsZero).Holds (withZero (Fin 2)) a) := by
  have two : ∀ a : ℕ → Fin 2, xIsZero.Holds (withZero (Fin 2)) a ↔ a 0 = 0 := fun a => Iff.rfl
  have twoAll : ∀ a : ℕ → Fin 2, ¬ (Formula.all 0 xIsZero).Holds (withZero (Fin 2)) a := by
    intro a h
    have h1 : (1 : Fin 2) = 0 := by simpa using (two _).1 (h 1)
    exact absurd h1 (by decide)
  have ints : ∀ a : ℕ → ℤ, ¬ (Formula.all 0 xIsZero).Holds (withZero ℤ) a := by
    intro a h
    have h1 : Function.update a 0 1 0 = 0 := h 1
    simp at h1
  have notCorrect : ¬ Correct.{0, 0, 0} {xIsZero} (.all 0 xIsZero) := by
    intro h
    refine twoAll (fun _ => 0) (h (Fin 2) (withZero (Fin 2)) (fun _ => 0) ?_)
    intro γ hγ
    rw [Finset.mem_singleton.1 hγ]
    exact (two _).2 rfl
  have line : Derivable {xIsZero} xIsZero := .assumption (by simp)
  exact ⟨fun h => notCorrect (correct_of_derivable (h _ _ 0 line)),
    fun h => notCorrect (h _ _ 0 (correct_of_derivable line)),
    careless_derivation.1, careless_derivation.2, ints, two, twoAll⟩

/-! ### Derivable or not? -/

/-- The language with two relation symbols `P` and `Q` with one place. -/
inductive PQ : ℕ → Type
  | P : PQ 1
  | Q : PQ 1

def pqLanguage : Language.{0, 0} where
  Fn _ := Empty
  Rel := PQ

/-- `P(x)` and `Q(x)` for the variable with number `x`. -/
def P (x : ℕ) : Formula pqLanguage := .rel PQ.P ![.var x]
def Q (x : ℕ) : Formula pqLanguage := .rel PQ.Q ![.var x]

/-- The four sentences; `x` and `y` are the variables number `0` and `1`. -/
def sentenceA : Formula pqLanguage :=
  (Formula.all 0 ((P 0).or (Q 0))).imp ((Formula.all 0 (P 0)).or (.all 0 (Q 0)))
def sentenceB : Formula pqLanguage :=
  ((Formula.ex 0 (P 0)).and (.ex 0 (Q 0))).imp (.ex 0 ((P 0).and (Q 0)))
def sentenceC : Formula pqLanguage := .ex 0 ((P 0).imp (.all 1 (P 1)))
def sentenceD : Formula pqLanguage :=
  (Formula.all 0 ((P 0).imp (Q 0))).imp ((Formula.all 0 (P 0)).imp (.all 0 (Q 0)))

/-- `{0, 1}` with `P` true exactly for `0` and `Q` exactly for `1`. -/
def evenOdd : Str pqLanguage (Fin 2) where
  fn f := f.elim
  rel R := match R with
    | .P => {v | v 0 = 0}
    | .Q => {v | v 0 = 1}

/-- Step 1. -/
theorem step_one (a : ℕ → Fin 2) : ¬ sentenceA.Holds evenOdd a ∧ ¬ sentenceB.Holds evenOdd a := by
  have hP : ∀ b : ℕ → Fin 2, (P 0).Holds evenOdd b ↔ b 0 = 0 := fun b => Iff.rfl
  have hQ : ∀ b : ℕ → Fin 2, (Q 0).Holds evenOdd b ↔ b 0 = 1 := fun b => Iff.rfl
  constructor
  · simp only [sentenceA, Formula.Holds, hP, hQ, Function.update_self]
    decide
  · simp only [sentenceB, Formula.Holds, hP, hQ, Function.update_self]
    decide

/-- Step 2. -/
theorem step_two (M : Type w) [Nonempty M] (S : Str pqLanguage M) (a : ℕ → M) :
    sentenceC.Holds S a := by
  have hP : ∀ (x : ℕ) (b : ℕ → M), (P x).Holds S b ↔ (fun _ => b x) ∈ S.rel PQ.P := by
    intro x b
    have e : (fun i => ((![Term.var x] : Fin 1 → Term pqLanguage) i).value S b) = fun _ => b x := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    change (fun i => ((![Term.var x] : Fin 1 → Term pqLanguage) i).value S b) ∈ _ ↔ _
    rw [e]
  simp only [sentenceC, Formula.Holds, hP, Function.update_self]
  by_cases h : ∀ m : M, (fun _ => m) ∈ S.rel PQ.P
  · obtain ⟨m⟩ := ‹Nonempty M›
    exact ⟨m, fun _ => h⟩
  · obtain ⟨m, hm⟩ := not_forall.1 h
    exact ⟨m, fun k => absurd k hm⟩

/-- Replacing a variable by itself changes nothing in `P(x)` and `Q(x)`. -/
private theorem subst_self : (P 0).subst 0 (.var 0) = P 0 ∧ (Q 0).subst 0 (.var 0) = Q 0 := by
  constructor <;> simp only [P, Q, Formula.subst] <;> congr 1 <;> funext i <;>
    rw [Subsingleton.elim i 0] <;> rfl

/-- Step 3. -/
theorem step_three : Derivable ∅ sentenceD := by
  let Γ : Finset (Formula pqLanguage) := {.all 0 (P 0), .all 0 ((P 0).imp (Q 0))}
  have h1 : Derivable Γ ((P 0).imp (Q 0)) := by
    have h : Derivable Γ (.all 0 ((P 0).imp (Q 0))) := .assumption (by simp [Γ])
    have k := Derivable.all_elim (t := .var 0) (by simp [P, Q, Formula.FreeFor]) h
    simpa only [Formula.subst, subst_self.1, subst_self.2] using k
  have h2 : Derivable Γ (P 0) := by
    have h : Derivable Γ (.all 0 (P 0)) := .assumption (by simp [Γ])
    have k := Derivable.all_elim (t := .var 0) (by simp [P, Formula.FreeFor]) h
    simpa only [subst_self.1] using k
  have h3 : Derivable Γ (Q 0) := .imp_elim h1 h2
  have h4 : Derivable Γ (.all 0 (Q 0)) := .all_intro (by simp [Γ, Formula.free]) h3
  exact .imp_intro (.imp_intro (by simpa [Γ] using h4))

/-- Step 4, line by line. Here `χ` is (c) and `Δ` consists of `¬χ` and `P(x)`. -/
theorem step_four : Derivable ∅ sentenceC := by
  let χ := sentenceC
  let Δ : Finset (Formula pqLanguage) := {P 0, χ.not}
  have sub : ∀ z, ((P 0).imp (.all 1 (P 1))).subst 0 (.var z) = (P z).imp (.all 1 (P 1)) := by
    intro z
    simp only [Formula.subst, one_ne_zero, ite_false, P]
    congr 2 <;> [skip; congr 1] <;> funext i <;> rw [Subsingleton.elim i 0] <;> rfl
  have notFree : 0 ∉ (Formula.all 1 (P 1)).free := by simp [P, Formula.free, Term.vars]
  -- line 1
  have l1 : Derivable (insert (P 1) (insert (P 1).not Δ)) (.all 1 (P 1)) := by
    refine .contradiction (.imp_elim (φ := P 1) ?_ ?_)
    · exact .assumption (by simp [Formula.not])
    · exact .assumption (by simp)
  -- line 2
  have l2 : Derivable (insert (P 1).not Δ) ((P 1).imp (.all 1 (P 1))) := .imp_intro l1
  -- line 3
  have l3 : Derivable (insert (P 1).not Δ) χ :=
    .ex_intro (t := .var 1) ⟨trivial, fun h => absurd h.1 (fun k => notFree ⟨k, h.2⟩)⟩
      (by rw [sub]; exact l2)
  -- line 4
  have l4 : Derivable (insert (P 1).not Δ) .bot :=
    .imp_elim (φ := χ) (.assumption (by simp [Δ, Formula.not])) l3
  have l4' : Derivable Δ (P 1) := .contradiction l4
  -- line 5
  have l5 : Derivable Δ (.all 1 (P 1)) :=
    .all_intro (by simp [Δ, χ, sentenceC, P, Formula.not, Formula.free, Term.vars]) l4'
  -- line 6
  have l6 : Derivable {χ.not} ((P 0).imp (.all 1 (P 1))) := .imp_intro l5
  have l6' : Derivable {χ.not} χ :=
    .ex_intro (t := .var 0) ⟨trivial, fun h => absurd h.1 (fun k => notFree ⟨k, h.2⟩)⟩
      (by rw [sub]; exact l6)
  have l6'' : Derivable {χ.not} .bot := .imp_elim (φ := χ) (.assumption (by simp [Formula.not])) l6'
  exact .contradiction (by simpa using l6'')

/-- Step 5. -/
theorem step_five :
    (¬ Derivable ∅ sentenceA ∧ ¬ Derivable ∅ sentenceB) ∧
    ∀ (M : Type w) [Nonempty M] (S : Str pqLanguage M) (a : ℕ → M),
      sentenceC.Holds S a ∧ sentenceD.Holds S a :=
  ⟨⟨fun h => (step_one fun _ => 0).1 (correct_of_derivable h _ evenOdd _ (by simp)),
      fun h => (step_one fun _ => 0).2 (correct_of_derivable h _ evenOdd _ (by simp))⟩,
    fun M _ S a => ⟨correct_of_derivable step_four M S a (by simp),
      correct_of_derivable step_three M S a (by simp)⟩⟩

/-- Certifies `x.logic.sentences.derivable.solution`. (a) and (b) are false in the structure of Step 1,
so they are not true in every structure and not derivable; (c) and (d) are derivable without assumptions
and true in every structure. Step 2, the direct proof that (c) is true, is `step_two`. -/
theorem derivable_solution :
    (∀ a : ℕ → Fin 2, ¬ sentenceA.Holds evenOdd a ∧ ¬ sentenceB.Holds evenOdd a) ∧
    (∀ (M : Type w) [Nonempty M] (S : Str pqLanguage M) (a : ℕ → M), sentenceC.Holds S a) ∧
    (∀ (M : Type w) [Nonempty M] (S : Str pqLanguage M) (a : ℕ → M), sentenceD.Holds S a) ∧
    Derivable ∅ sentenceC ∧ Derivable ∅ sentenceD ∧
    ¬ Derivable ∅ sentenceA ∧ ¬ Derivable ∅ sentenceB :=
  ⟨step_one, fun M _ S a => (step_five.2 M S a).1, fun M _ S a => (step_five.2 M S a).2,
    step_four, step_three, step_five.{0}.1⟩

/-! ### A derivation, line by line -/

/-- A language with one relation symbol, with two places. -/
def rLanguage : Language.{0, 0} where
  Fn _ := Empty
  Rel k := PLift (k = 2)

/-- `R(x,y)`; `x` and `y` are the variables number `0` and `1`. -/
def Rxy : Formula rLanguage := .rel (k := 2) ⟨rfl⟩ ![.var 0, .var 1]

/-- `∃ x ∀ y R(x,y)` and `∀ y ∃ x R(x,y)`. -/
def exAll : Formula rLanguage := .ex 0 (.all 1 Rxy)
def allEx : Formula rLanguage := .all 1 (.ex 0 Rxy)

/-- The natural numbers with `R(x,y)` for `y < x`. -/
def greater : Str rLanguage ℕ where
  fn f := f.elim
  rel R := {v | v (Fin.cast R.down.symm 1) < v (Fin.cast R.down.symm 0)}

private theorem free_Rxy : Rxy.free = {0, 1} := by
  ext z
  simp [Rxy, Formula.free, Fin.exists_fin_two, Term.vars]

private theorem Rxy_subst_self (z : ℕ) : Rxy.subst z (.var z) = Rxy := by
  simp only [Rxy, Formula.subst]
  congr 1
  funext i
  fin_cases i <;> simp [Term.subst] <;> intro h <;> rw [h]

/-- The six lines. -/
theorem six_lines :
    Derivable {.all 1 Rxy, exAll} (.all 1 Rxy) ∧
    Derivable {.all 1 Rxy, exAll} Rxy ∧
    Derivable {.all 1 Rxy, exAll} (.ex 0 Rxy) ∧
    Derivable {.all 1 Rxy, exAll} allEx ∧
    Derivable {exAll} exAll ∧
    Derivable {exAll} allEx := by
  have l1 : Derivable {.all 1 Rxy, exAll} (.all 1 Rxy) := .assumption (by simp)
  have l2 : Derivable {.all 1 Rxy, exAll} Rxy := by
    have h := Derivable.all_elim (t := .var 1) (by simp [Rxy, Formula.FreeFor]) l1
    rwa [Rxy_subst_self] at h
  have l3 : Derivable {.all 1 Rxy, exAll} (.ex 0 Rxy) :=
    .ex_intro (t := .var 0) (by simp [Rxy, Formula.FreeFor]) (by rwa [Rxy_subst_self])
  have l4 : Derivable {.all 1 Rxy, exAll} allEx :=
    .all_intro (by simp [exAll, Formula.free]) l3
  have l5 : Derivable {exAll} exAll := .assumption (by simp)
  have l6 : Derivable {exAll} allEx :=
    .ex_elim (by simp [exAll, Formula.free]) (by simp [allEx, Formula.free]) l5 l4
  exact ⟨l1, l2, l3, l4, l5, l6⟩

/-- Certifies `logic.sentences.eg-derivation`: the six lines, each derived from the lines it names; the
start of the way back, with `y` free in the new assumption `R(x,y)`; and the structure which shows that the
converse is not derivable. -/
theorem eg_derivation :
    (Derivable {.all 1 Rxy, exAll} (.all 1 Rxy) ∧
      Derivable {.all 1 Rxy, exAll} Rxy ∧
      Derivable {.all 1 Rxy, exAll} (.ex 0 Rxy) ∧
      Derivable {.all 1 Rxy, exAll} allEx ∧
      Derivable {exAll} exAll ∧
      Derivable {exAll} allEx) ∧
    (Derivable {allEx} (.ex 0 Rxy) ∧ 1 ∈ Rxy.free) ∧
    (∀ a : ℕ → ℕ, allEx.Holds greater a ∧ ¬ exAll.Holds greater a) ∧
    ¬ Derivable {allEx} exAll := by
  have hR : ∀ b : ℕ → ℕ, Rxy.Holds greater b ↔ b 1 < b 0 := fun b => Iff.rfl
  have model : ∀ a : ℕ → ℕ, allEx.Holds greater a ∧ ¬ exAll.Holds greater a := by
    intro a
    constructor
    · intro n
      exact ⟨n + 1, (hR _).2 (by simp)⟩
    · rintro ⟨m, hm⟩
      have h := (hR _).1 (hm m)
      simp at h
  refine ⟨six_lines, ⟨?_, by simp [free_Rxy]⟩, model, fun h => ?_⟩
  · have h : Derivable {allEx} allEx := .assumption (by simp)
    have k := Derivable.all_elim (t := .var 1) (by simp [Rxy, Formula.FreeFor, Term.vars]) h
    simpa only [Formula.subst, Rxy_subst_self, zero_ne_one, ite_false] using k
  · refine (model fun _ => 0).2 (correct_of_derivable h ℕ greater _ ?_)
    intro γ hγ
    rw [Finset.mem_singleton.1 hγ]
    exact (model _).1

end Arche.Lessons.First.W1Sentences.Rules

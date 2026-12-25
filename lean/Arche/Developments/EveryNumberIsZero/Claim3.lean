import Arche.Developments.EveryNumberIsZero.Claim1

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.logic.sentences.rules.every-number-is-zero`, stated in the section
"What the rules respect".

The proof follows the reading: in a fixed structure each rule leads from correct lines to a correct line,
and strong induction on the number of the line does the rest.
-/

namespace Arche.Developments.EveryNumberIsZero.Claim3

open Arche.Lessons.First.W1Sentences Arche.Lessons.First.W1Sentences.Syntax
open Arche.Lessons.First.W1Sentences.Rules Claim1
open scoped Classical

universe u v w

variable {L : Language.{u, v}} {M : Type w}

/-- The line `Γ ⊢ φ` is correct in the structure `S`: `φ` is true for every assignment for which all
formulas of `Γ` are true. -/
def CorrectIn (S : Str L M) (l : Line L) : Prop :=
  ∀ a : ℕ → M, (∀ γ ∈ l.1, γ.Holds S a) → l.2.Holds S a

/-- All of `Γ, φ` is true if all of `Γ` and `φ` are. -/
theorem holds_insert {S : Str L M} {a : ℕ → M} {Γ : Finset (Formula L)} {φ : Formula L}
    (hΓ : ∀ γ ∈ Γ, γ.Holds S a) (hφ : φ.Holds S a) : ∀ γ ∈ insert φ Γ, γ.Holds S a := by
  intro γ hγ
  rcases Finset.mem_insert.1 hγ with rfl | h
  · exact hφ
  · exact hΓ γ h

/-- A formula in which `x` is not free does not notice a change of the value of `x`. -/
theorem holds_update (S : Str L M) (a : ℕ → M) {φ : Formula L} {x : ℕ} (hx : x ∉ φ.free) (m : M) :
    φ.Holds S (Function.update a x m) ↔ φ.Holds S a :=
  Semantics.free_variables S φ fun _ hy => Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _

/-- To prove "every". -/
theorem prove_every (S : Str L M) {Γ : Finset (Formula L)} {φ : Formula L} {x : ℕ}
    (hx : ∀ γ ∈ Γ, x ∉ γ.free) (h : CorrectIn S (Γ, φ)) : CorrectIn S (Γ, .all x φ) :=
  fun a hΓ m => h (Function.update a x m) fun γ hγ => (holds_update S a (hx γ hγ) m).2 (hΓ γ hγ)

/-- To use "some". -/
theorem use_some (S : Str L M) {Γ : Finset (Formula L)} {φ χ : Formula L} {x : ℕ}
    (hx : ∀ γ ∈ Γ, x ∉ γ.free) (hχ : x ∉ χ.free) (h : CorrectIn S (Γ, .ex x φ))
    (k : CorrectIn S (insert φ Γ, χ)) : CorrectIn S (Γ, χ) := by
  intro a hΓ
  obtain ⟨m, hm⟩ := h a hΓ
  exact (holds_update S a hχ m).1 (k (Function.update a x m)
    (holds_insert (fun γ hγ => (holds_update S a (hx γ hγ) m).2 (hΓ γ hγ)) hm))

/-- Each rule leads from lines that are correct in `S` to a line that is correct in `S`. -/
theorem rule_correct (S : Str L M) {r : Name} {ps : List (Line L)} {c : Line L} (hr : Rule r ps c)
    (h : ∀ p ∈ ps, CorrectIn S p) : CorrectIn S c := by
  cases hr with
  | assumed k => exact fun a hΓ => hΓ _ k
  | @proveAnd Γ φ ψ =>
    exact fun a hΓ => ⟨h (Γ, φ) (by simp) a hΓ, h (Γ, ψ) (by simp) a hΓ⟩
  | useAndLeft => exact fun a hΓ => (h _ (List.mem_singleton_self _) a hΓ).1
  | useAndRight => exact fun a hΓ => (h _ (List.mem_singleton_self _) a hΓ).2
  | proveOrLeft => exact fun a hΓ => Or.inl (h _ (List.mem_singleton_self _) a hΓ)
  | proveOrRight => exact fun a hΓ => Or.inr (h _ (List.mem_singleton_self _) a hΓ)
  | @useOr Γ φ ψ χ =>
    intro a hΓ
    rcases h (Γ, φ.or ψ) (by simp) a hΓ with hφ | hψ
    · exact h (insert φ Γ, χ) (by simp) a (holds_insert hΓ hφ)
    · exact h (insert ψ Γ, χ) (by simp) a (holds_insert hΓ hψ)
  | proveIf => exact fun a hΓ hφ => h _ (List.mem_singleton_self _) a (holds_insert hΓ hφ)
  | @useIf Γ φ ψ => exact fun a hΓ => h (Γ, φ.imp ψ) (by simp) a hΓ (h (Γ, φ) (by simp) a hΓ)
  | @byContradiction Γ φ =>
    intro a hΓ
    by_contra hφ
    have hn : φ.not.Holds S a := fun k => hφ k
    exact h _ (List.mem_singleton_self _) a (holds_insert hΓ hn)
  | proveEvery k => exact prove_every S k (h _ (List.mem_singleton_self _))
  | @useEvery Γ φ x t k =>
    exact fun a hΓ => (Semantics.substitution S φ x t k a).2
      (h _ (List.mem_singleton_self _) a hΓ (t.value S a))
  | @proveSome Γ φ x t k =>
    exact fun a hΓ => ⟨t.value S a, (Semantics.substitution S φ x t k a).1
      (h _ (List.mem_singleton_self _) a hΓ)⟩
  | @useSome Γ φ χ x k k' =>
    exact use_some S k k' (h (Γ, .ex x φ) (by simp)) (h (insert φ Γ, χ) (by simp))
  | equalToItself => exact fun _ _ => rfl
  | @equalForEqual Γ φ x s t hs ht =>
    intro a hΓ
    have e : s.value S a = t.value S a := h (Γ, .eq s t) (by simp) a hΓ
    have h1 := (Semantics.substitution S φ x s hs a).1 (h (Γ, φ.subst x s) (by simp) a hΓ)
    rw [e] at h1
    exact (Semantics.substitution S φ x t ht a).2 h1

/-- Every derivable line is correct in every structure. -/
theorem derivable_correct (S : Str L M) {Γ : Finset (Formula L)} {φ : Formula L} (h : Derivable Γ φ) :
    CorrectIn S (Γ, φ) := by
  obtain ⟨ls, d⟩ := (derivable_iff Γ φ).1 h
  exact d.all_lines (P := CorrectIn S) (fun _ _ _ hr k => rule_correct S hr k) _ (by simp)

/-- The integers as a structure for any language: all function symbols, in particular the constants, mean
`0`, and no relation holds. -/
def integers (L : Language.{u, v}) : Str L ℤ where
  fn _ _ := 0
  rel _ := ∅

/-- `∀ x, x = c` for a constant `c`; `x` is the variable number `0`. -/
def everyIs (c : L.Fn 0) : Formula L := .all 0 (.eq (.var 0) (.app c Fin.elim0))

/-- The claim `m3`, for every language `L`. -/
theorem certificate (L : Language.{u, v}) :
    -- each rule leads from correct lines to a correct line, in every structure
    (∀ (M : Type w) [Nonempty M] (S : Str L M) (r : Name) (ps : List (Line L)) (c : Line L),
      Rule r ps c → (∀ p ∈ ps, CorrectIn S p) → CorrectIn S c) ∧
    -- so every line of a derivation is correct in every structure
    (∀ ls : List (Line L), IsDerivation ls →
      ∀ c ∈ ls, ∀ (M : Type w) [Nonempty M] (S : Str L M), CorrectIn S c) ∧
    -- what is derivable from `Γ` is true wherever all of `Γ` is
    (∀ (Γ : Finset (Formula L)) (φ : Formula L), Derivable Γ φ →
      ∀ (M : Type w) [Nonempty M] (S : Str L M) (a : ℕ → M), (∀ γ ∈ Γ, γ.Holds S a) → φ.Holds S a) ∧
    -- a sentence that is derivable without assumptions is true in every structure
    (∀ φ : Formula L, φ.free = ∅ → Derivable ∅ φ →
      ∀ (M : Type w) [Nonempty M] (S : Str L M) (a : ℕ → M), φ.Holds S a) ∧
    -- one structure in which a sentence is false refutes all proofs of it
    (∀ (φ : Formula L) (M : Type w) [Nonempty M] (S : Str L M), φ.free = ∅ →
      (∀ a : ℕ → M, ¬ φ.Holds S a) → ¬ Derivable ∅ φ) ∧
    -- `∀ x, x = 0` is false in the integers and not derivable, for the language with `0` alone and for
    -- every constant of every language
    ((∀ a : ℕ → ℤ, ¬ (Formula.all 0 xIsZero).Holds (withZero ℤ) a) ∧
      ¬ Derivable ∅ (Formula.all 0 xIsZero) ∧ ∀ c : L.Fn 0, ¬ Derivable ∅ (everyIs c)) ∧
    -- `⊥` is not derivable
    ¬ Derivable (∅ : Finset (Formula L)) .bot := by
  have one : ∀ a : ℕ → ℤ, ¬ (Formula.all 0 xIsZero).Holds (withZero ℤ) a :=
    false_generalise.2.2.2.2.1
  refine ⟨fun M _ S r ps c hr h => rule_correct S hr h,
    fun ls d c hc M _ S => d.all_lines (P := CorrectIn S) (fun _ _ _ hr k => rule_correct S hr k) c hc,
    fun Γ φ h M _ S => derivable_correct S h, fun φ _ h M _ S a => derivable_correct S h a (by simp),
    fun φ M _ S _ hφ h => ?_, ⟨one, fun h => one (fun _ => 0) (derivable_correct _ h _ (by simp)),
      fun c h => ?_⟩, fun h => derivable_correct (integers L) h (fun _ => 0) (by simp)⟩
  · let a : ℕ → M := fun _ => Classical.arbitrary M
    exact hφ a (derivable_correct S h a (by simp))
  · have h1 : Function.update (fun _ => (0 : ℤ)) 0 1 0 = 0 :=
      derivable_correct (integers L) h (fun _ => 0) (by simp) 1
    simp at h1

end Arche.Developments.EveryNumberIsZero.Claim3

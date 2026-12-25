import Arche.Lessons.First.W1Sentences.Rules

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.logic.sentences.rules.every-number-is-zero`, stated in the problem
"The barber".
-/

namespace Arche.Developments.EveryNumberIsZero.Claim5

open Arche.Lessons.First.W1Sentences.Syntax Arche.Lessons.First.W1Sentences.Rules
open scoped Classical

universe u v w

/-- `R(x,y)`, "`x` shaves `y`", for the variables with the numbers `x` and `y`. -/
def R (x y : ℕ) : Formula rLanguage := .rel (k := 2) ⟨rfl⟩ ![.var x, .var y]

/-- `(R(x,y) → ¬ R(y,y)) ∧ (¬ R(y,y) → R(x,y))`. -/
def shaves (x y : ℕ) : Formula rLanguage := ((R x y).imp (R y y).not).and ((R y y).not.imp (R x y))

/-- The sentence of part 1; `x` and `y` are the variables number `0` and `1`. -/
def barber : Formula rLanguage := .ex 0 (.all 1 (shaves 0 1))

/-- The relation that a structure gives to `R`. -/
def relation {M : Type w} (S : Str rLanguage M) (p q : M) : Prop := ![p, q] ∈ S.rel (k := 2) ⟨rfl⟩

theorem holds_R {M : Type w} (S : Str rLanguage M) (a : ℕ → M) (x y : ℕ) :
    (R x y).Holds S a ↔ relation S (a x) (a y) := by
  have e : (fun i => ((![.var x, .var y] : Fin 2 → Term rLanguage) i).value S a) = ![a x, a y] := by
    funext i
    fin_cases i <;> rfl
  simp only [R, Formula.Holds, relation, e]

/-- The sentence says that somebody shaves exactly those who do not shave themselves. -/
theorem holds_barber {M : Type w} (S : Str rLanguage M) (a : ℕ → M) :
    barber.Holds S a ↔ ∃ p, ∀ q, relation S p q ↔ ¬ relation S q q := by
  simp only [barber, shaves, Formula.not, Formula.Holds, holds_R, Function.update_self, ne_eq,
    zero_ne_one, not_false_eq_true, Function.update_of_ne, iff_iff_implies_and_implies]

/-- No relation on any set has a barber. -/
theorem no_barber {M : Type w} (r : M → M → Prop) : ¬ ∃ p, ∀ q, r p q ↔ ¬ r q q := by
  rintro ⟨p, h⟩
  have h1 : ¬ r p p := fun k => (h p).1 k k
  exact h1 ((h p).2 h1)

/-- What holds for every `y` holds for `x`: the sentence with `x` for `y`. -/
theorem shaves_subst : (shaves 0 1).subst 1 (.var 0) = shaves 0 0 := by
  have h : ∀ x : ℕ, x = 0 ∨ x = 1 → (R x 1).subst 1 (.var 0) = R 0 0 := by
    rintro x (rfl | rfl) <;> simp only [R, Formula.subst] <;> congr 1 <;> funext i <;>
      fin_cases i <;> simp [Term.subst]
  simp only [shaves, Formula.not, Formula.subst, h 0 (Or.inl rfl), h 1 (Or.inr rfl)]

/-- The denial of the sentence is derived without assumptions, by the argument of part 2. -/
theorem derivation : Derivable ∅ barber.not := by
  let Γ : Finset (Formula rLanguage) := {.all 1 (shaves 0 1), barber}
  -- use "every", with `x` for `y`; under any further assumptions
  have h1 : ∀ Δ : Finset (Formula rLanguage), Formula.all 1 (shaves 0 1) ∈ Δ →
      Derivable Δ (shaves 0 0) := by
    intro Δ h
    have k := Derivable.all_elim (t := .var 0) (by simp [shaves, R, Formula.not, Formula.FreeFor])
      (Derivable.assumption h)
    rwa [shaves_subst] at k
  -- if `R(x,x)`, then `¬ R(x,x)`, a contradiction
  have h2 : Derivable (insert (R 0 0) Γ) .bot := by
    have k : Derivable (insert (R 0 0) Γ) (R 0 0) := .assumption (by simp)
    exact .imp_elim (.imp_elim (.and_left (h1 _ (by simp [Γ]))) k) k
  -- so `¬ R(x,x)`
  have h3 : Derivable Γ (R 0 0).not := .imp_intro h2
  -- but then `R(x,x)`, a contradiction again
  have h4 : Derivable Γ .bot := .imp_elim h3 (.imp_elim (.and_right (h1 _ (by simp [Γ]))) h3)
  -- use "some"
  have h5 : Derivable {barber} .bot :=
    .ex_elim (x := 0) (φ := .all 1 (shaves 0 1)) (by simp [barber, Formula.free])
      (by simp [Formula.free]) (.assumption (by simp [barber])) h4
  exact .imp_intro (by simpa using h5)

/-- The set of the `n` with `n ∉ A_n` is none of the `A_k`: else `k` would be a barber among the
numbers, where `R(k,n)` says `n ∈ A_k`. -/
theorem diagonal (A : ℕ → Set ℕ) (k : ℕ) : {n | n ∉ A n} ≠ A k := by
  intro e
  refine no_barber (fun p q : ℕ => q ∈ A p) ⟨k, fun n => ?_⟩
  rw [← e]
  rfl

/-- The claim `m5`. -/
theorem certificate :
    -- part 1: it is a sentence, and it says what it should
    (barber.free = ∅ ∧ ∀ (M : Type w) (S : Str rLanguage M) (a : ℕ → M),
      barber.Holds S a ↔ ∃ p, ∀ q, relation S p q ↔ ¬ relation S q q) ∧
    -- part 2: it is false in every structure, and its denial is derivable without assumptions
    (∀ (M : Type w) (S : Str rLanguage M) (a : ℕ → M), ¬ barber.Holds S a) ∧
    Derivable ∅ barber.not ∧
    -- part 3, for sets: the set of the `n` with `n ∉ A_n` is none of the `A_k`
    (∀ (A : ℕ → Set ℕ) (k : ℕ), {n | n ∉ A n} ≠ A k) ∧
    -- part 3, for formulas `φ_n` with at most the free variable `x_n`, in any structure on the natural
    -- numbers: no `φ_k` defines the set of the `n` for which `φ_n` is false for `n`
    ∀ (L : Language.{u, v}) (S : Str L ℕ) (φ : ℕ → Formula L) (x : ℕ → ℕ), (∀ n, (φ n).free ⊆ {x n}) →
      ∀ D : Set ℕ, (∀ n, n ∈ D ↔ ∀ a : ℕ → ℕ, a (x n) = n → ¬ (φ n).Holds S a) →
        ¬ ∃ k, ∀ n, n ∈ D ↔ ∀ a : ℕ → ℕ, a (x k) = n → (φ k).Holds S a := by
  refine ⟨⟨?_, fun M S a => holds_barber S a⟩,
    fun M S a h => no_barber _ ((holds_barber S a).1 h), derivation, diagonal, ?_⟩
  · ext z
    simp only [barber, shaves, R, Formula.not, Formula.free, Set.mem_sdiff, Set.mem_union,
      Set.mem_ofPred_eq, Fin.exists_fin_two, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Term.vars, Set.mem_singleton_iff]
    tauto
  · rintro L S φ x hφ D hD ⟨k, hk⟩
    have key : ∀ m n (a : ℕ → ℕ), a (x m) = n → ((φ m).Holds S a ↔ (φ m).Holds S fun _ => n) := by
      intro m n a h
      refine Arche.Lessons.First.W1Sentences.Semantics.free_variables S (φ m) fun y hy => ?_
      rw [Set.mem_singleton_iff.1 (hφ m hy), h]
    refine diagonal (fun m => {n | (φ m).Holds S fun _ => n}) k (Set.ext fun n => ?_)
    have h1 : n ∈ D ↔ ¬ (φ n).Holds S fun _ => n :=
      (hD n).trans ⟨fun h => h _ rfl, fun h a ha k => h ((key n n a ha).1 k)⟩
    have h2 : n ∈ D ↔ (φ k).Holds S fun _ => n :=
      (hk n).trans ⟨fun h => h _ rfl, fun h a ha => (key k n a ha).2 h⟩
    exact h1.symm.trans h2

end Arche.Developments.EveryNumberIsZero.Claim5

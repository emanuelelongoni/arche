import Arche.Lessons.First.W1Types.Terms

set_option autoImplicit false

namespace Arche.Developments.NameTheNumbers.Claim2

/-!
Certificate for the claim `m2` of `dev.logic.objects.evidence.name-the-numbers`, stated in the sections
"What you have in your hand" and "The same rules twice".

Terms, types and intuitionistic deductions are those of the certificate of `logic.typed.proofs`. A
variable is written as its position in the context, so that `lam` binds position `0`. That certificate
also has a one-point type, which the page does not have. So the correspondence is proved here a second
time for exactly the types and the terms of the page.
-/

open Arche.Lessons.Lambda.Kripke (F D neg)
open Arche.Lessons.First.W1Types.Terms (Ty Tm Has form refuteBoth proofs_are_elements)
open Arche.Lessons.First.W1Types.Terms.Ty Arche.Lessons.First.W1Types.Terms.Tm

/-- `λp.(π₂ p, π₁ p)`, the exchange of a pair. -/
def exchange : Tm := lam (pair (snd (var 0)) (fst (var 0)))

/-! ### The correspondence for the types of the page -/

/-- The rules of the page's table, and variables. The types are made from basic types and `0` with `×`,
`+` and `→`. These are the formulas `F`, read as types: `.bot` is `0`, `.conj` is `×`, `.disj` is `+`
and `.imp` is `→`. -/
inductive Made : List F → Tm → F → Prop
  | var {Γ : List F} {i : ℕ} {A : F} : Γ[i]? = some A → Made Γ (var i) A
  | lam {Γ : List F} {t : Tm} {A B : F} : Made (A :: Γ) t B → Made Γ (lam t) (.imp A B)
  | app {Γ : List F} {f a : Tm} {A B : F} : Made Γ f (.imp A B) → Made Γ a A → Made Γ (app f a) B
  | pair {Γ : List F} {a b : Tm} {A B : F} :
      Made Γ a A → Made Γ b B → Made Γ (pair a b) (.conj A B)
  | fst {Γ : List F} {p : Tm} {A B : F} : Made Γ p (.conj A B) → Made Γ (fst p) A
  | snd {Γ : List F} {p : Tm} {A B : F} : Made Γ p (.conj A B) → Made Γ (snd p) B
  | inl {Γ : List F} {a : Tm} {A B : F} : Made Γ a A → Made Γ (inl a) (.disj A B)
  | inr {Γ : List F} {b : Tm} {A B : F} : Made Γ b B → Made Γ (inr b) (.disj A B)
  | cases {Γ : List F} {c t u : Tm} {A B C : F} :
      Made Γ c (.disj A B) → Made (A :: Γ) t C → Made (B :: Γ) u C → Made Γ (cases c t u) C
  | abort {Γ : List F} {z : Tm} {C : F} : Made Γ z .bot → Made Γ (abort z) C

theorem cons_set (A : F) (Γ : List F) : {x | x ∈ A :: Γ} = insert A {x | x ∈ Γ} := by
  ext x
  simp

/-- Walk through the term and write down for each part only its type. -/
theorem erase {Γ : List F} {t : Tm} {A : F} (h : Made Γ t A) : D {x | x ∈ Γ} A := by
  induction h with
  | var e => exact .hyp (List.mem_of_getElem? e)
  | lam _ i => exact .intro (cons_set _ _ ▸ i)
  | app _ _ i j => exact .mp i j
  | pair _ _ i j => exact .pair i j
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i
  | inl _ i => exact .left i
  | inr _ i => exact .right i
  | cases _ _ _ i j k => exact .casesOnOr i (cons_set _ _ ▸ j) (cons_set _ _ ▸ k)
  | abort _ i => exact .absurd i

/-- Walk through the deduction and write in each line a term beside the formula. -/
theorem decorate {g : Set F} {x : F} (d : D g x) :
    ∀ Γ : List F, g = {x | x ∈ Γ} → ∃ t, Made Γ t x := by
  induction d with
  | hyp m =>
    rintro Γ rfl
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp m
    exact ⟨_, .var hi⟩
  | pair _ _ i j =>
    intro Γ e
    obtain ⟨_, h⟩ := i Γ e
    obtain ⟨_, k⟩ := j Γ e
    exact ⟨_, .pair h k⟩
  | fst _ i => exact fun Γ e => (i Γ e).elim fun _ h => ⟨_, .fst h⟩
  | snd _ i => exact fun Γ e => (i Γ e).elim fun _ h => ⟨_, .snd h⟩
  | left _ i => exact fun Γ e => (i Γ e).elim fun _ h => ⟨_, .inl h⟩
  | right _ i => exact fun Γ e => (i Γ e).elim fun _ h => ⟨_, .inr h⟩
  | casesOnOr _ _ _ i j k =>
    intro Γ e
    obtain ⟨_, h⟩ := i Γ e
    obtain ⟨_, ht⟩ := j (_ :: Γ) (by rw [cons_set, e])
    obtain ⟨_, hu⟩ := k (_ :: Γ) (by rw [cons_set, e])
    exact ⟨_, .cases h ht hu⟩
  | intro _ i =>
    intro Γ e
    obtain ⟨_, h⟩ := i (_ :: Γ) (by rw [cons_set, e])
    exact ⟨_, .lam h⟩
  | mp _ _ i j =>
    intro Γ e
    obtain ⟨_, h⟩ := i Γ e
    obtain ⟨_, k⟩ := j Γ e
    exact ⟨_, .app h k⟩
  | absurd _ i => exact fun Γ e => (i Γ e).elim fun _ h => ⟨_, .abort h⟩

/-! ### The rule of contradiction -/

/-- Deductions with the intuitionistic rules and the rule of contradiction: if the assumption "not `A`"
leads to a contradiction, then `A`. -/
inductive Classical : Set F → F → Prop
  | hyp {g : Set F} {a : F} : a ∈ g → Classical g a
  | pair {g : Set F} {a b : F} : Classical g a → Classical g b → Classical g (.conj a b)
  | fst {g : Set F} {a b : F} : Classical g (.conj a b) → Classical g a
  | snd {g : Set F} {a b : F} : Classical g (.conj a b) → Classical g b
  | left {g : Set F} {a b : F} : Classical g a → Classical g (.disj a b)
  | right {g : Set F} {a b : F} : Classical g b → Classical g (.disj a b)
  | casesOnOr {g : Set F} {a b c : F} : Classical g (.disj a b) → Classical (insert a g) c →
      Classical (insert b g) c → Classical g c
  | intro {g : Set F} {a b : F} : Classical (insert a g) b → Classical g (.imp a b)
  | mp {g : Set F} {a b : F} : Classical g (.imp a b) → Classical g a → Classical g b
  | absurd {g : Set F} {a : F} : Classical g .bot → Classical g a
  | contradiction {g : Set F} {a : F} : Classical (insert (neg a) g) .bot → Classical g a

/-- Every intuitionistic deduction is one of these. -/
theorem classical_of {g : Set F} {a : F} (d : D g a) : Classical g a := by
  induction d with
  | hyp m => exact .hyp m
  | pair _ _ i j => exact .pair i j
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i
  | left _ i => exact .left i
  | right _ i => exact .right i
  | casesOnOr _ _ _ i j k => exact .casesOnOr i j k
  | intro _ i => exact .intro i
  | mp _ _ i j => exact .mp i j
  | absurd _ i => exact .absurd i

/-- From "not (`A` or not `A`)" a contradiction follows, by the intuitionistic rules. -/
theorem refuted {g : Set F} {a : F} (m : neg (.disj a (neg a)) ∈ g) : D g .bot :=
  .mp (.hyp m) (.right (.intro (.mp (.hyp (Set.mem_insert_of_mem _ m)) (.left (.hyp (Set.mem_insert _ _))))))

/-- The claim `m2`. -/
theorem certificate :
    -- the exchange of a pair is a term of the type `A × B → B × A`, for all types
    (∀ A B : Ty, Has [] exchange (arr (prod A B) (prod B A))) ∧
    -- `λf.(λx.f(inl x), λy.f(inr y))` is a term of the type `¬(A + B) → ¬A × ¬B`, for all types
    (∀ A B : Ty, Has [] refuteBoth (arr (sum A B).not (prod A.not B.not))) ∧
    -- both also by the rules of the page's table alone
    (∀ A B : F, Made [] exchange (.imp (.conj A B) (.conj B A)) ∧
      Made [] refuteBoth (.imp (neg (.disj A B)) (.conj (neg A) (neg B)))) ∧
    -- terms and intuitionistic deductions correspond (the certificate of `logic.typed.proofs`)
    (∀ (Γ : List Ty) (B : Ty), (∃ t, Has Γ t B) ↔ D {x | x ∈ Γ.map form} (form B)) ∧
    -- the same for exactly the types and the terms of the page
    (∀ (Γ : List F) (B : F), D {x | x ∈ Γ} B ↔ ∃ t, Made Γ t B) ∧
    -- with the rule of contradiction, `A` or not `A` can be deduced without assumptions, for every `A`
    (∀ A : F, Classical ∅ (.disj A (neg A))) ∧
    -- the same with the elimination of a double negation: one instance of it is enough
    ∀ A : F, D {.imp (neg (neg (.disj A (neg A)))) (.disj A (neg A))} (.disj A (neg A)) := by
  refine ⟨fun A B => .lam (.pair (.snd (.var rfl)) (.fst (.var rfl))), proofs_are_elements.2.2.1,
    fun A B => ⟨.lam (.pair (.snd (.var rfl)) (.fst (.var rfl))),
      .lam (.pair (.lam (.app (.var rfl) (.inl (.var rfl)))) (.lam (.app (.var rfl) (.inr (.var rfl)))))⟩,
    proofs_are_elements.1, fun Γ B => ⟨fun d => decorate d Γ rfl, fun ⟨_, h⟩ => erase h⟩,
    fun A => .contradiction (classical_of (refuted (Set.mem_insert _ _))),
    fun A => .mp (.hyp rfl) (.intro (refuted (Set.mem_insert _ _)))⟩

end Arche.Developments.NameTheNumbers.Claim2

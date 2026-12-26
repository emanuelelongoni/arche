import Arche.Lessons.Next.N8Truth.Renaming
import Mathlib.Data.W.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.Sum

/-!
# A language with new constants

Auxiliary file for `logic.truth.witnesses.proof` and `logic.truth.model-existence.proof`: the language
with the new constants `c₀, c₁, c₂, …`, the formulas of the old language in it, forgetting the new
constants in a structure, and the fact that a countable language has countably many formulas.
-/

namespace Arche.Lessons.Next.N8Truth.Enlarged

open Arche.Lessons.First.W1Sentences Syntax Semantics Rules Lists Renaming
open scoped Classical

universe u v w

variable {L : Language.{u, v}}

/-- The function symbols of `L` and the new constants `c₀, c₁, c₂, …`. -/
inductive NewFn (L : Language.{u, v}) : ℕ → Type u
  | old {k : ℕ} : L.Fn k → NewFn L k
  | new : ℕ → NewFn L 0

/-- The larger language. -/
def larger (L : Language.{u, v}) : Language.{u, v} := ⟨NewFn L, L.Rel⟩

/-- The constant `c_n`. -/
def new (n : ℕ) : (larger L).Fn 0 := NewFn.new n

theorem new_injective : Function.Injective (new : ℕ → (larger L).Fn 0) :=
  fun _ _ h => NewFn.new.inj h

/-- A term of the old language as a term of the larger one. -/
def liftTerm : Term L → Term (larger L)
  | .var x => .var x
  | .app f t => .app (L := larger L) (NewFn.old f) fun i => liftTerm (t i)

/-- A formula of the old language as a formula of the larger one. -/
def lift : Formula L → Formula (larger L)
  | .bot => .bot
  | .eq s t => .eq (liftTerm s) (liftTerm t)
  | .rel R t => .rel (L := larger L) R fun i => liftTerm (t i)
  | .and φ ψ => .and (lift φ) (lift ψ)
  | .or φ ψ => .or (lift φ) (lift ψ)
  | .imp φ ψ => .imp (lift φ) (lift ψ)
  | .all x φ => .all x (lift φ)
  | .ex x φ => .ex x (lift φ)

theorem vars_lift (t : Term L) : (liftTerm t).vars = t.vars := by
  induction t with
  | var _ => rfl
  | app f t ih => ext x; exact exists_congr fun i => by rw [ih]

theorem free_lift (φ : Formula L) : (lift φ).free = φ.free := by
  induction φ with
  | bot => rfl
  | eq s t => simp only [lift, Formula.free, vars_lift]
  | rel R t => simp only [lift, Formula.free, vars_lift]
  | and _ _ h k | or _ _ h k | imp _ _ h k => simp only [lift, Formula.free, h, k]
  | all _ _ h | ex _ _ h => simp only [lift, Formula.free, h]

theorem termSymbols_lift (n : ℕ) (t : Term L) : ⟨0, new n⟩ ∉ termSymbols (liftTerm t) := by
  induction t with
  | var _ => exact id
  | app f t ih =>
    rintro (h | ⟨i, hi⟩)
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
      cases eq_of_heq h2
    · exact ih i hi

/-- A formula of the old language contains no new constant. -/
theorem symbols_lift (n : ℕ) (φ : Formula L) : ⟨0, new n⟩ ∉ symbols (lift φ) := by
  induction φ with
  | bot => exact id
  | eq s t => exact fun h => h.elim (termSymbols_lift n s) (termSymbols_lift n t)
  | rel R t => rintro ⟨i, hi⟩; exact termSymbols_lift n (t i) hi
  | and _ _ h k | or _ _ h k | imp _ _ h k => exact fun h' => h'.elim h k
  | all _ _ h | ex _ _ h => exact h

/-! ### The old set in the larger language -/

/-- Replace all new constants and read the result in the old language. -/
def back : Change (larger L) L where
  fn _ f := match f with
    | .old g => some g
    | .new _ => none
  rel _ R := R

theorem back_liftTerm (y : ℕ) (t : Term L) : back.term y (liftTerm t) = t := by
  induction t with
  | var _ => rfl
  | app f t ih => exact congrArg (Term.app f) (funext ih)

theorem back_lift (y : ℕ) (φ : Formula L) : back.formula y (lift φ) = φ := by
  induction φ with
  | bot => rfl
  | eq s t => simp only [lift, Change.formula, back_liftTerm]
  | rel R t => exact congrArg (Formula.rel R) (funext fun i => back_liftTerm y (t i))
  | and _ _ h k | or _ _ h k | imp _ _ h k => simp only [lift, Change.formula, h, k]
  | all _ _ h | ex _ _ h => simp only [lift, Change.formula, h]

/-- **Step 1 of `logic.truth.witnesses.proof`, the last claim.** A consistent set remains consistent in
the larger language: in a derivation of `⊥` the new constants can be replaced by a variable. -/
theorem consistent_lift {T : Set (Formula L)} (hT : Consistent T) : Consistent (lift '' T) := by
  rintro ⟨Γ, h1, h2⟩
  obtain ⟨F, hF, h3⟩ := derivable_replace back h2
  obtain ⟨y, hy⟩ := hF.exists_notMem
  refine hT ⟨Γ.image (back.formula y), fun γ hγ => ?_, h3 y hy⟩
  obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hγ)
  obtain ⟨φ, hφ, rfl⟩ := h1 hδ
  rwa [back_lift]

theorem sentences_lift {T : Set (Formula L)} (hT : Sentences T) : Sentences (lift '' T) := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact (free_lift φ).trans (hT φ hφ)

/-! ### Forgetting which elements the new constants name -/

/-- The same elements, functions and relations, without the names `c_n`. -/
def forget {M : Type w} (S : Str (larger L) M) : Str L M where
  fn f := S.fn (NewFn.old f)
  rel {_} R := S.rel R

theorem value_forget {M : Type w} (S : Str (larger L) M) (a : ℕ → M) (t : Term L) :
    (liftTerm t).value S a = t.value (forget S) a := by
  induction t with
  | var _ => rfl
  | app f t ih => exact congrArg (S.fn (NewFn.old f)) (funext ih)

/-- A formula without new constants is true for the same assignments. -/
theorem holds_forget {M : Type w} (S : Str (larger L) M) (φ : Formula L) (a : ℕ → M) :
    (lift φ).Holds S a ↔ φ.Holds (forget S) a := by
  induction φ generalizing a with
  | bot => exact Iff.rfl
  | eq s t => simp only [lift, Formula.Holds, value_forget]
  | rel R t => simp only [lift, Formula.Holds, value_forget]; exact Iff.rfl
  | and _ _ h k => exact and_congr (h a) (k a)
  | or _ _ h k => exact or_congr (h a) (k a)
  | imp _ _ h k => exact imp_congr (h a) (k a)
  | all _ _ h => exact forall_congr' fun _ => h _
  | ex _ _ h => exact exists_congr fun _ => h _

/-! ### Lists of all terms and formulas -/

/-- The signs that can stand at the beginning of a term, and the number of parts that follow. -/
abbrev TermSign (L : Language.{u, v}) := ℕ ⊕ Σ k, L.Fn k

abbrev termParts : TermSign L → Type
  | .inl _ => Fin 0
  | .inr f => Fin f.1

def termTree : Term L → WType (termParts (L := L))
  | .var x => ⟨.inl x, Fin.elim0⟩
  | .app f t => ⟨.inr ⟨_, f⟩, fun i => termTree (t i)⟩

theorem termTree_injective : Function.Injective (termTree (L := L)) := by
  intro s
  induction s with
  | var x =>
    intro t h
    cases t with
    | var y => simp only [termTree, WType.mk.injEq, Sum.inl.injEq] at h; rw [h.1]
    | app f t => simp [termTree] at h
  | app f s ih =>
    intro t h
    cases t with
    | var y => simp [termTree] at h
    | app g t =>
      simp only [termTree, WType.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      obtain rfl := eq_of_heq h1
      exact congrArg _ (funext fun i => ih i (congrFun (eq_of_heq h2) i))

theorem countable_term (hL : CountableLanguage L) : Countable (Term L) := by
  have := hL.1
  have : Encodable (TermSign L) := Encodable.ofCountable _
  have : ∀ s : TermSign L, Fintype (termParts s) := by rintro (_ | _) <;> exact inferInstance
  have : ∀ s : TermSign L, Encodable (termParts s) := by rintro (_ | _) <;> exact inferInstance
  exact termTree_injective.countable

/-- The signs of a formula with the terms that belong to them: `⊥`, an equation, a relation; `∧`, `∨`,
`→`; `∀ x`, `∃ x`. -/
abbrev FormulaSign (L : Language.{u, v}) :=
  (Unit ⊕ (Term L × Term L) ⊕ Σ k, L.Rel k × (Fin k → Term L)) ⊕ (Fin 3 ⊕ (Bool × ℕ))

abbrev formulaParts : FormulaSign L → Type
  | .inl _ => Fin 0
  | .inr (.inl _) => Fin 2
  | .inr (.inr _) => Fin 1

def formulaTree : Formula L → WType (formulaParts (L := L))
  | .bot => ⟨.inl (.inl ()), Fin.elim0⟩
  | .eq s t => ⟨.inl (.inr (.inl (s, t))), Fin.elim0⟩
  | .rel R t => ⟨.inl (.inr (.inr ⟨_, R, t⟩)), Fin.elim0⟩
  | .and φ ψ => ⟨.inr (.inl 0), ![formulaTree φ, formulaTree ψ]⟩
  | .or φ ψ => ⟨.inr (.inl 1), ![formulaTree φ, formulaTree ψ]⟩
  | .imp φ ψ => ⟨.inr (.inl 2), ![formulaTree φ, formulaTree ψ]⟩
  | .all x φ => ⟨.inr (.inr (true, x)), ![formulaTree φ]⟩
  | .ex x φ => ⟨.inr (.inr (false, x)), ![formulaTree φ]⟩

theorem formulaTree_injective : Function.Injective (formulaTree (L := L)) := by
  intro φ
  induction φ with
  | bot => intro ψ h; cases ψ <;> simp [formulaTree] at h ⊢
  | eq s t =>
    intro ψ h
    cases ψ <;> simp [formulaTree] at h ⊢
    exact h
  | rel R t =>
    intro ψ h
    cases ψ with
    | rel R' t' =>
      simp only [formulaTree, WType.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.inj_iff] at h
      obtain ⟨⟨rfl, h1⟩, -⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h1)
      rfl
    | _ => simp [formulaTree] at h
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h
    cases ψ with
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ =>
      first
      | (simp [formulaTree] at h; done)
      | (simp only [formulaTree, WType.mk.injEq, true_and] at h
         have h1 := eq_of_heq h
         rw [ih₁ (congrFun h1 0), ih₂ (congrFun h1 1)])
    | _ => simp [formulaTree] at h
  | all x φ ih | ex x φ ih =>
    intro ψ h
    cases ψ with
    | all y ψ | ex y ψ =>
      first
      | (simp [formulaTree] at h; done)
      | (simp only [formulaTree, WType.mk.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
         obtain ⟨rfl, h2⟩ := h
         rw [ih (congrFun (eq_of_heq h2) 0)])
    | _ => simp [formulaTree] at h

/-- The formulas of a countable language can be put in a list. -/
theorem countable_formula (hL : CountableLanguage L) : Countable (Formula L) := by
  have := hL.2
  have := countable_term hL
  have : Encodable (FormulaSign L) := Encodable.ofCountable _
  have : ∀ s : FormulaSign L, Fintype (formulaParts s) := by
    rintro (_ | _ | _) <;> exact inferInstance
  have : ∀ s : FormulaSign L, Encodable (formulaParts s) := by
    rintro (_ | _ | _) <;> exact inferInstance
  exact formulaTree_injective.countable

/-- The larger language is countable if `L` is. -/
theorem countable_larger (hL : CountableLanguage L) : CountableLanguage (larger L) := by
  refine ⟨fun k => ?_, hL.2⟩
  have := hL.1 k
  let f : NewFn L k → L.Fn k ⊕ ℕ := fun
    | .old g => .inl g
    | .new n => .inr n
  refine Function.Injective.countable (f := f) fun a b h => ?_
  cases a <;> cases b <;> simp_all [f] <;> rfl

end Arche.Lessons.Next.N8Truth.Enlarged

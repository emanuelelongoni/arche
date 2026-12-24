import Arche.Lessons.First.W1Sentences.Syntax
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
Certificates for `logic.sentences.free-variables.proof` and `logic.sentences.substitution.proof`.

`free_variables` and `substitution` are the two theorems in the form in which other files use them.
-/

namespace Arche.Lessons.First.W1Sentences.Semantics

open Function Syntax

universe u v w
variable {L : Language.{u, v}} {M : Type w}

/-! ### Only the free variables matter -/

/-- logic.sentences.free-variables.proof, step 1. -/
theorem value_congr (S : Str L M) (t : Term L) {a b : ℕ → M} (h : ∀ x ∈ t.vars, a x = b x) :
    t.value S a = t.value S b := by
  induction t with
  | var x => exact h x rfl
  | app f t ih =>
    have h1 : (fun i => (t i).value S a) = fun i => (t i).value S b :=
      funext fun i => ih i fun x hx => h x ⟨i, hx⟩
    exact congrArg (S.fn f) h1

/-- logic.sentences.free-variables.proof, the observation in step 4: if `a` and `b` agree on the free
variables other than `x`, then the changed assignments agree on all of them. -/
theorem update_agree {φ : Formula L} {x : ℕ} {a b : ℕ → M} (h : ∀ y ∈ φ.free \ {x}, a y = b y)
    (m : M) : ∀ y ∈ φ.free, update a x m y = update b x m y := by
  intro y hy
  by_cases e : y = x
  · subst e; simp
  · rw [update_of_ne e, update_of_ne e]
    exact h y ⟨hy, e⟩

/-- **logic.sentences.free-variables**, the displayed equivalence. -/
theorem free_variables (S : Str L M) (φ : Formula L) {a b : ℕ → M}
    (h : ∀ x ∈ φ.free, a x = b x) : φ.Holds S a ↔ φ.Holds S b := by
  induction φ generalizing a b with
  -- step 2
  | bot => exact Iff.rfl
  | eq s t =>
    have hs := value_congr S s fun x hx => h x (Or.inl hx)
    have ht := value_congr S t fun x hx => h x (Or.inr hx)
    simp only [Formula.Holds, hs, ht]
  | rel R t =>
    have ht : (fun i => (t i).value S a) = fun i => (t i).value S b :=
      funext fun i => value_congr S (t i) fun x hx => h x ⟨i, hx⟩
    simp only [Formula.Holds, ht]
  -- step 3
  | and φ ψ ih₁ ih₂ =>
    exact and_congr (ih₁ fun x hx => h x (Or.inl hx)) (ih₂ fun x hx => h x (Or.inr hx))
  | or φ ψ ih₁ ih₂ =>
    exact or_congr (ih₁ fun x hx => h x (Or.inl hx)) (ih₂ fun x hx => h x (Or.inr hx))
  | imp φ ψ ih₁ ih₂ =>
    exact imp_congr (ih₁ fun x hx => h x (Or.inl hx)) (ih₂ fun x hx => h x (Or.inr hx))
  -- step 4
  | all x φ ih => exact forall_congr' fun m => ih (update_agree h m)
  | ex x φ ih => exact exists_congr fun m => ih (update_agree h m)

/-- `M ⊨ φ(m₁, …, m_k)`, where the variables `x₁, …, x_k` are listed by `x`: the formula is true for an
assignment that gives `x i` the element `m i`. -/
def HoldsAt (S : Str L M) (φ : Formula L) {k : ℕ} (x : Fin k → ℕ) (m : Fin k → M) : Prop :=
  ∃ a : ℕ → M, (∀ i, a (x i) = m i) ∧ φ.Holds S a

/-- For different variables there is an assignment with prescribed values. -/
theorem exists_assignment [Nonempty M] {k : ℕ} {x : Fin k → ℕ} (hx : Injective x)
    (m : Fin k → M) : ∃ a : ℕ → M, ∀ i, a (x i) = m i :=
  ⟨extend x m fun _ => Classical.arbitrary M, fun i => hx.extend_apply m _ i⟩

/-- Which of these assignments is taken does not matter. -/
theorem holdsAt_iff (S : Str L M) {φ : Formula L} {k : ℕ} {x : Fin k → ℕ} {m : Fin k → M}
    (hφ : φ.free ⊆ Set.range x) {a : ℕ → M} (ha : ∀ i, a (x i) = m i) :
    HoldsAt S φ x m ↔ φ.Holds S a := by
  constructor
  · rintro ⟨b, hb, h⟩
    refine (free_variables S φ fun y hy => ?_).1 h
    obtain ⟨i, rfl⟩ := hφ hy
    rw [hb, ha]
  · exact fun h => ⟨a, ha, h⟩

/-- **logic.sentences.free-variables.proof.** The whole statement: the equivalence; a sentence is true
for all assignments or false for all; and for `φ(x₁, …, x_k)` the truth at `m₁, …, m_k` is meaningful:
there is an assignment with these values, and each of them gives the same answer. -/
theorem free_variables_full [Nonempty M] (S : Str L M) (φ : Formula L) :
    (∀ a b : ℕ → M, (∀ x ∈ φ.free, a x = b x) → (φ.Holds S a ↔ φ.Holds S b)) ∧
    (φ.free = ∅ → (∀ a, φ.Holds S a) ∨ ∀ a, ¬ φ.Holds S a) ∧
    ∀ (k : ℕ) (x : Fin k → ℕ), Injective x → φ.free ⊆ Set.range x → ∀ m : Fin k → M,
      (∃ a : ℕ → M, ∀ i, a (x i) = m i) ∧
        ∀ a : ℕ → M, (∀ i, a (x i) = m i) → (HoldsAt S φ x m ↔ φ.Holds S a) := by
  refine ⟨fun a b h => free_variables S φ h, fun h0 => ?_, fun k x hx hφ m =>
    ⟨exists_assignment hx m, fun a ha => holdsAt_iff S hφ ha⟩⟩
  have key : ∀ a b : ℕ → M, φ.Holds S a ↔ φ.Holds S b := fun a b =>
    free_variables S φ fun x hx => by simp [h0] at hx
  by_cases h : φ.Holds S fun _ => Classical.arbitrary M
  · exact Or.inl fun a => (key _ a).1 h
  · exact Or.inr fun a ha => h ((key a _).1 ha)

/-! ### Putting a term in place of a variable -/

/-- logic.sentences.substitution.proof, step 1. -/
theorem value_subst (S : Str L M) (x : ℕ) (t s : Term L) (a : ℕ → M) :
    (Term.subst x t s).value S a = s.value S (update a x (t.value S a)) := by
  induction s with
  | var y =>
    by_cases e : y = x
    · subst e; simp [Term.subst, Term.value]
    · simp [Term.subst, Term.value, e]
  | app f s ih =>
    simp only [Term.subst, Term.value]
    exact congrArg (S.fn f) (funext ih)

/-- Where `x` does not occur, nothing is replaced in a term. -/
theorem term_subst_of_not_mem {x : ℕ} {t s : Term L} (h : x ∉ s.vars) : Term.subst x t s = s := by
  induction s with
  | var y =>
    have e : y ≠ x := fun e => h e.symm
    simp [Term.subst, e]
  | app f s ih =>
    simp only [Term.subst]
    exact congrArg (Term.app f) (funext fun i => ih i fun hi => h ⟨i, hi⟩)

/-- Where `x` has no free occurrence, nothing is replaced in a formula. -/
theorem subst_of_not_free {x : ℕ} {t : Term L} {φ : Formula L} (h : x ∉ φ.free) :
    φ.subst x t = φ := by
  induction φ with
  | bot => rfl
  | eq r s =>
    simp only [Formula.subst, term_subst_of_not_mem fun hr => h (Or.inl hr),
      term_subst_of_not_mem fun hs => h (Or.inr hs)]
  | rel R s =>
    simp only [Formula.subst]
    exact congrArg (Formula.rel R) (funext fun i => term_subst_of_not_mem fun hi => h ⟨i, hi⟩)
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
    simp only [Formula.subst, ih₁ fun hr => h (Or.inl hr), ih₂ fun hs => h (Or.inr hs)]
  | all y φ ih | ex y φ ih =>
    by_cases e : y = x
    · simp [Formula.subst, e]
    · simp only [Formula.subst, e, ite_false, ih fun hx => h ⟨hx, fun e' => e e'.symm⟩]

/-- logic.sentences.substitution.proof, step 3: if `x` has no free occurrence, nothing is replaced, and
the two assignments differ only at `x`. -/
theorem substitution_of_not_free (S : Str L M) {φ : Formula L} {x : ℕ} (t : Term L)
    (h : x ∉ φ.free) (a : ℕ → M) :
    (φ.subst x t).Holds S a ↔ φ.Holds S (update a x (t.value S a)) := by
  rw [subst_of_not_free h]
  refine free_variables S φ fun y hy => ?_
  have e : y ≠ x := fun e => h (e ▸ hy)
  rw [update_of_ne e]

/-- logic.sentences.substitution.proof, the core of step 4, for one element `m`. -/
theorem substitution_under (S : Str L M) {ψ : Formula L} {x y : ℕ} {t : Term L} (hyx : y ≠ x)
    (hy : y ∉ t.vars)
    (ih : ∀ b : ℕ → M, (ψ.subst x t).Holds S b ↔ ψ.Holds S (update b x (t.value S b)))
    (a : ℕ → M) (m : M) :
    (ψ.subst x t).Holds S (update a y m) ↔
      ψ.Holds S (update (update a x (t.value S a)) y m) := by
  have h1 : t.value S (update a y m) = t.value S a :=
    value_congr S t fun z hz => update_of_ne (ne_of_mem_of_not_mem hz hy) _ _
  rw [ih, h1, update_comm hyx]

/-- **logic.sentences.substitution.proof.** If `t` is free for `x` in `φ`, then `φ[t/x]` is true for `a`
exactly if `φ` is true for `a[x ↦ t^M[a]]`. -/
theorem substitution (S : Str L M) (φ : Formula L) (x : ℕ) (t : Term L) (h : φ.FreeFor x t)
    (a : ℕ → M) : (φ.subst x t).Holds S a ↔ φ.Holds S (update a x (t.value S a)) := by
  induction φ generalizing a with
  -- step 2
  | bot => exact Iff.rfl
  | eq r s => simp only [Formula.subst, Formula.Holds, value_subst]
  | rel R s => simp only [Formula.subst, Formula.Holds, value_subst]
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ h.1 a) (ih₂ h.2 a)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ h.1 a) (ih₂ h.2 a)
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ h.1 a) (ih₂ h.2 a)
  | all y ψ ih =>
    by_cases hx : x ∈ (Formula.all y ψ).free
    · -- step 4
      have e : y ≠ x := fun e => hx.2 e.symm
      simp only [Formula.subst, e, ite_false]
      exact forall_congr' (substitution_under S e (h hx).1 (ih (h hx).2) a)
    · -- step 3
      exact substitution_of_not_free S t hx a
  | ex y ψ ih =>
    by_cases hx : x ∈ (Formula.ex y ψ).free
    · have e : y ≠ x := fun e => hx.2 e.symm
      simp only [Formula.subst, e, ite_false]
      exact exists_congr (substitution_under S e (h hx).1 (ih (h hx).2) a)
    · exact substitution_of_not_free S t hx a

/-- The example in `logic.sentences.substitution`, for any function symbols `·`, `+` and `1`, with the
variables `x, y, z` numbered `0, 1, 2`: the result of replacing `x` by `z + 1` in `∃ y, y · y = x`, and
that `z + 1` is free for `x` there. -/
theorem substitution_example (mul add : L.Fn 2) (one : L.Fn 0) :
    let t : Term L := .app add ![.var 2, .app one ![]]
    let sq : Term L := .app mul ![.var 1, .var 1]
    (Formula.ex 1 (.eq sq (.var 0))).subst 0 t = .ex 1 (.eq sq t) ∧
      (Formula.ex 1 (.eq sq (.var 0))).FreeFor 0 t := by
  refine ⟨?_, fun _ => ⟨?_, trivial⟩⟩
  · simp only [Formula.subst, Term.subst, one_ne_zero, ite_false, ite_true]
    congr 3
    funext i
    fin_cases i <;> rfl
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact absurd hi (by simp [Term.vars])
    · obtain ⟨j, -⟩ := hi
      exact j.elim0

/-! ### Renaming a bound variable -/

/-- The letters that stand at a quantifier. -/
def quantified : Formula L → Set ℕ
  | .bot | .eq _ _ | .rel _ _ => ∅
  | .and φ ψ | .or φ ψ | .imp φ ψ => quantified φ ∪ quantified ψ
  | .all x φ | .ex x φ => insert x (quantified φ)

/-- The variables that occur in a formula at all: in a term, free or bound, or at a quantifier. -/
def occurs : Formula L → Set ℕ
  | .bot => ∅
  | .eq s t => s.vars ∪ t.vars
  | .rel _ t => {x | ∃ i, x ∈ (t i).vars}
  | .and φ ψ | .or φ ψ | .imp φ ψ => occurs φ ∪ occurs ψ
  | .all x φ | .ex x φ => insert x (occurs φ)

theorem free_subset_occurs (φ : Formula L) : φ.free ⊆ occurs φ := by
  induction φ with
  | bot | eq _ _ | rel _ _ => exact subset_rfl
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ | imp _ _ h₁ h₂ => exact Set.union_subset_union h₁ h₂
  | all _ _ h | ex _ _ h => exact fun _ hz => Or.inr (h hz.1)

theorem quantified_subset_occurs (φ : Formula L) : quantified φ ⊆ occurs φ := by
  induction φ with
  | bot | eq _ _ | rel _ _ => exact Set.empty_subset _
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ | imp _ _ h₁ h₂ => exact Set.union_subset_union h₁ h₂
  | all _ _ h | ex _ _ h => exact Set.insert_subset_insert h

theorem finite_vars (t : Term L) : t.vars.Finite := by
  induction t with
  | var x => exact Set.finite_singleton x
  | app f t ih =>
    have h : (Term.app f t).vars = ⋃ i, (t i).vars := by ext; simp [Term.vars]
    rw [h]
    exact Set.finite_iUnion ih

theorem finite_occurs (φ : Formula L) : (occurs φ).Finite := by
  induction φ with
  | bot => exact Set.finite_empty
  | eq s t => exact (finite_vars s).union (finite_vars t)
  | rel R t =>
    have h : occurs (Formula.rel R t) = ⋃ i, (t i).vars := by ext; simp [occurs]
    rw [h]
    exact Set.finite_iUnion fun i => finite_vars (t i)
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ | imp _ _ h₁ h₂ => exact h₁.union h₂
  | all x _ h | ex x _ h => exact h.insert x

/-- Inserting a term changes no letter at a quantifier. -/
theorem quantified_subst (x : ℕ) (t : Term L) (φ : Formula L) :
    quantified (φ.subst x t) = quantified φ := by
  induction φ with
  | bot | eq _ _ | rel _ _ => rfl
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ | imp _ _ h₁ h₂ => simp only [Formula.subst, quantified, h₁, h₂]
  | all y _ h | ex y _ h =>
    by_cases e : y = x
    · simp only [Formula.subst, e, ite_true]
    · simp only [Formula.subst, e, ite_false, quantified, h]

/-- If no letter at a quantifier of `φ` is a variable of `t`, then `t` is free for `x` in `φ`. -/
theorem freeFor_of_quantified {φ : Formula L} {t : Term L} (x : ℕ)
    (h : ∀ y ∈ quantified φ, y ∉ t.vars) : φ.FreeFor x t := by
  induction φ with
  | bot | eq _ _ | rel _ _ => trivial
  | and _ _ h₁ h₂ | or _ _ h₁ h₂ | imp _ _ h₁ h₂ =>
    exact ⟨h₁ fun y hy => h y (Or.inl hy), h₂ fun y hy => h y (Or.inr hy)⟩
  | all y _ ih | ex y _ ih =>
    exact fun _ => ⟨h y (Or.inl rfl), ih fun z hz => h z (Or.inr hz)⟩

/-- logic.sentences.substitution.proof, the core of step 5, for one element `m`. -/
theorem rename_under (S : Str L M) {ψ : Formula L} (y : ℕ) {z : ℕ} (hz : z ∉ occurs ψ)
    (a : ℕ → M) (m : M) :
    ψ.Holds S (update a y m) ↔ (ψ.subst y (.var z)).Holds S (update a z m) := by
  have h1 : ψ.FreeFor y (.var z) := freeFor_of_quantified y fun w hw hwz =>
    hz (quantified_subset_occurs ψ ((show w = z from hwz) ▸ hw))
  have h2 : (Term.var z : Term L).value S (update a z m) = m := by
    simp [Term.value]
  rw [substitution S ψ y _ h1, h2]
  refine free_variables S ψ fun w hw => ?_
  have e : w ≠ z := fun e => hz (e ▸ free_subset_occurs ψ hw)
  by_cases e' : w = y
  · subst e'; simp
  · rw [update_of_ne e', update_of_ne e', update_of_ne e]

/-- `φ'` arises from `φ` by renaming bound variables: in parts of `φ`, from the inside to the outside,
`∀ y, ψ` becomes `∀ z, ψ[z/y]` for a letter `z` that does not occur in `ψ`, and the same with `∃`. -/
inductive Renamed : Formula L → Formula L → Prop
  | refl (φ : Formula L) : Renamed φ φ
  | and {φ φ' ψ ψ' : Formula L} : Renamed φ φ' → Renamed ψ ψ' → Renamed (.and φ ψ) (.and φ' ψ')
  | or {φ φ' ψ ψ' : Formula L} : Renamed φ φ' → Renamed ψ ψ' → Renamed (.or φ ψ) (.or φ' ψ')
  | imp {φ φ' ψ ψ' : Formula L} : Renamed φ φ' → Renamed ψ ψ' → Renamed (.imp φ ψ) (.imp φ' ψ')
  | all {ψ ψ' : Formula L} (y : ℕ) {z : ℕ} : Renamed ψ ψ' → z ∉ occurs ψ' →
      Renamed (.all y ψ) (.all z (ψ'.subst y (.var z)))
  | ex {ψ ψ' : Formula L} (y : ℕ) {z : ℕ} : Renamed ψ ψ' → z ∉ occurs ψ' →
      Renamed (.ex y ψ) (.ex z (ψ'.subst y (.var z)))

theorem Renamed.holds_iff {φ φ' : Formula L} (h : Renamed φ φ') (S : Str L M) (a : ℕ → M) :
    φ.Holds S a ↔ φ'.Holds S a := by
  induction h generalizing a with
  | refl φ => exact Iff.rfl
  | and _ _ h₁ h₂ => exact and_congr (h₁ a) (h₂ a)
  | or _ _ h₁ h₂ => exact or_congr (h₁ a) (h₂ a)
  | imp _ _ h₁ h₂ => exact imp_congr (h₁ a) (h₂ a)
  | all y _ hz ih => exact forall_congr' fun m => (ih _).trans (rename_under S y hz a m)
  | ex y _ hz ih => exact exists_congr fun m => (ih _).trans (rename_under S y hz a m)

/-- The bound variables can be renamed so that they avoid any given finite set of letters. -/
theorem exists_renamed {A : Set ℕ} (hA : A.Finite) (φ : Formula L) :
    ∃ φ', Renamed φ φ' ∧ ∀ y ∈ quantified φ', y ∉ A := by
  induction φ with
  | bot => exact ⟨_, .refl _, fun _ h => h.elim⟩
  | eq s t => exact ⟨_, .refl _, fun _ h => h.elim⟩
  | rel R t => exact ⟨_, .refl _, fun _ h => h.elim⟩
  | and _ _ h₁ h₂ =>
    obtain ⟨φ', r₁, q₁⟩ := h₁
    obtain ⟨ψ', r₂, q₂⟩ := h₂
    exact ⟨_, r₁.and r₂, fun y hy => hy.elim (q₁ y) (q₂ y)⟩
  | or _ _ h₁ h₂ =>
    obtain ⟨φ', r₁, q₁⟩ := h₁
    obtain ⟨ψ', r₂, q₂⟩ := h₂
    exact ⟨_, r₁.or r₂, fun y hy => hy.elim (q₁ y) (q₂ y)⟩
  | imp _ _ h₁ h₂ =>
    obtain ⟨φ', r₁, q₁⟩ := h₁
    obtain ⟨ψ', r₂, q₂⟩ := h₂
    exact ⟨_, r₁.imp r₂, fun y hy => hy.elim (q₁ y) (q₂ y)⟩
  | all x _ ih =>
    obtain ⟨ψ', r, q⟩ := ih
    obtain ⟨z, hz⟩ := (hA.union (finite_occurs ψ')).exists_notMem
    refine ⟨_, r.all x fun h => hz (Or.inr h), ?_⟩
    rintro y (rfl | hy)
    · exact fun h => hz (Or.inl h)
    · exact q y (quantified_subst x _ ψ' ▸ hy)
  | ex x _ ih =>
    obtain ⟨ψ', r, q⟩ := ih
    obtain ⟨z, hz⟩ := (hA.union (finite_occurs ψ')).exists_notMem
    refine ⟨_, r.ex x fun h => hz (Or.inr h), ?_⟩
    rintro y (rfl | hy)
    · exact fun h => hz (Or.inl h)
    · exact q y (quantified_subst x _ ψ' ▸ hy)

/-- **logic.sentences.substitution.proof.** The whole statement: the theorem on substitution; renaming
the variable of a quantifier `∀` or `∃`; a term is free for `x` if none of its variables stands at a
quantifier; and the bound variables of `φ` can be renamed to letters that occur neither in `φ` nor in
`t`, which changes the truth in no structure and makes `t` free for every variable. -/
theorem substitution_full :
    (∀ (φ : Formula L) (x : ℕ) (t : Term L), φ.FreeFor x t →
      ∀ (M : Type w) (S : Str L M) (a : ℕ → M),
        (φ.subst x t).Holds S a ↔ φ.Holds S (update a x (t.value S a))) ∧
    (∀ (ψ : Formula L) (y z : ℕ), z ∉ occurs ψ → ∀ (M : Type w) (S : Str L M) (a : ℕ → M),
      ((Formula.all y ψ).Holds S a ↔ (Formula.all z (ψ.subst y (.var z))).Holds S a) ∧
      ((Formula.ex y ψ).Holds S a ↔ (Formula.ex z (ψ.subst y (.var z))).Holds S a)) ∧
    (∀ (φ : Formula L) (t : Term L), (∀ y ∈ quantified φ, y ∉ t.vars) → ∀ x, φ.FreeFor x t) ∧
    ∀ (φ : Formula L) (t : Term L), ∃ φ', Renamed φ φ' ∧
      (∀ y ∈ quantified φ', y ∉ occurs φ ∧ y ∉ t.vars) ∧
      (∀ (M : Type w) (S : Str L M) (a : ℕ → M), φ.Holds S a ↔ φ'.Holds S a) ∧
      ∀ x, φ'.FreeFor x t := by
  refine ⟨fun φ x t h M S a => substitution S φ x t h a, fun ψ y z hz M S a =>
    ⟨forall_congr' (rename_under S y hz a), exists_congr (rename_under S y hz a)⟩,
    fun φ t h x => freeFor_of_quantified x h, fun φ t => ?_⟩
  obtain ⟨φ', r, q⟩ := exists_renamed ((finite_occurs φ).union (finite_vars t)) φ
  have q' : ∀ y ∈ quantified φ', y ∉ occurs φ ∧ y ∉ t.vars := fun y hy =>
    ⟨fun h => q y hy (Or.inl h), fun h => q y hy (Or.inr h)⟩
  exact ⟨φ', r, q', fun M S a => r.holds_iff S a, fun x =>
    freeFor_of_quantified x fun y hy => (q' y hy).2⟩

end Arche.Lessons.First.W1Sentences.Semantics

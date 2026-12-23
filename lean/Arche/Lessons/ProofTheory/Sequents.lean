import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Semantics
import Mathlib.Tactic

/-!
Formulas in negation normal form, sequents and derivations, as in `logic.proof-theory.calculus`.
Languages and terms are those of Mathlib; there is no sign for equality. A term may contain the
parameters `Sum.inl k` (`k : ℕ`) and the variables `Sum.inr i` (`i : Fin n`).
-/

namespace Arche.Lessons.ProofTheory.Sequents

open FirstOrder

universe u v w

/-- Terms with parameters from `ℕ` and with `n` free variables. -/
abbrev Tm (L : Language.{u, v}) (n : ℕ) := L.Term (ℕ ⊕ Fin n)

/-- Formulas with `n` free variables. A quantifier binds the last variable of its body. -/
inductive Fm (L : Language.{u, v}) : ℕ → Type (max u v)
  | top {n} : Fm L n
  | bot {n} : Fm L n
  | rel {n k} (R : L.Relations k) (ts : Fin k → Tm L n) : Fm L n
  | nrel {n k} (R : L.Relations k) (ts : Fin k → Tm L n) : Fm L n
  | and {n} (A B : Fm L n) : Fm L n
  | or {n} (A B : Fm L n) : Fm L n
  | all {n} (A : Fm L (n + 1)) : Fm L n
  | ex {n} (A : Fm L (n + 1)) : Fm L n

noncomputable instance (L : Language.{u, v}) (n : ℕ) : DecidableEq (Fm L n) := Classical.decEq _

variable {L : Language.{u, v}} {n m k : ℕ}

/-- The parameter with number `k` as a term. -/
abbrev par (k : ℕ) : Tm L n := .var (.inl k)

/-- The variable with number `i` as a term. -/
abbrev bv (i : Fin n) : Tm L n := .var (.inr i)

/-! ### Substitution -/

/-- Insert the terms `σ i` for the variables of a term. -/
def subT (σ : Fin n → Tm L m) (t : Tm L n) : Tm L m := t.subst (Sum.elim par σ)

/-- The substitution under a quantifier: the last variable is kept. -/
def up (σ : Fin n → Tm L m) : Fin (n + 1) → Tm L (m + 1) :=
  Fin.snoc (fun i => subT (fun j => bv j.castSucc) (σ i)) (bv (Fin.last m))

namespace Fm

/-- The negation: exchange the signs, atoms and negated atoms, and the connectives. -/
def neg : {n : ℕ} → Fm L n → Fm L n
  | _, top => bot
  | _, bot => top
  | _, rel R ts => nrel R ts
  | _, nrel R ts => rel R ts
  | _, and A B => or A.neg B.neg
  | _, or A B => and A.neg B.neg
  | _, all A => ex A.neg
  | _, ex A => all A.neg

/-- Insert the terms `σ i` for the free variables of a formula. -/
def sub : {n m : ℕ} → (Fin n → Tm L m) → Fm L n → Fm L m
  | _, _, _, top => top
  | _, _, _, bot => bot
  | _, _, σ, rel R ts => rel R fun i => subT σ (ts i)
  | _, _, σ, nrel R ts => nrel R fun i => subT σ (ts i)
  | _, _, σ, and A B => and (A.sub σ) (B.sub σ)
  | _, _, σ, or A B => or (A.sub σ) (B.sub σ)
  | _, _, σ, all A => all (A.sub (up σ))
  | _, _, σ, ex A => ex (A.sub (up σ))

/-- `A(t)` for a closed term `t`. -/
def inst (A : Fm L 1) (t : Tm L 0) : Fm L 0 := A.sub fun _ => t

end Fm

/-! ### Symbols -/

/-- The symbols that can occur: relation symbols, function symbols and constants, parameters. -/
inductive Sym (L : Language.{u, v}) : Type (max u v)
  | rel {k : ℕ} (R : L.Relations k)
  | fn {k : ℕ} (f : L.Functions k)
  | par (k : ℕ)

/-- The symbols in a term. -/
def symT : Tm L n → Set (Sym L)
  | .var (.inl k) => {Sym.par k}
  | .var (.inr _) => ∅
  | .func f ts => {Sym.fn f} ∪ ⋃ i, symT (ts i)

/-- The symbols in a formula. -/
def Fm.sym : {n : ℕ} → Fm L n → Set (Sym L)
  | _, .top => ∅
  | _, .bot => ∅
  | _, .rel R ts => {Sym.rel R} ∪ ⋃ i, symT (ts i)
  | _, .nrel R ts => {Sym.rel R} ∪ ⋃ i, symT (ts i)
  | _, .and A B => A.sym ∪ B.sym
  | _, .or A B => A.sym ∪ B.sym
  | _, .all A => A.sym
  | _, .ex A => A.sym

/-- The formula contains no parameters. -/
def Fm.NoPar (A : Fm L n) : Prop := ∀ k, Sym.par k ∉ A.sym

/-- The symbols in a set of closed formulas. -/
def symS (Γ : Set (Fm L 0)) : Set (Sym L) := ⋃ F ∈ Γ, F.sym

theorem symT_finite (t : Tm L n) : (symT t).Finite := by
  induction t with
  | var a => rcases a with k | i <;> simp [symT]
  | func f ts ih => exact (Set.finite_singleton _).union (Set.finite_iUnion ih)

theorem Fm.sym_finite (A : Fm L n) : A.sym.Finite := by
  induction A with
  | top | bot => exact Set.finite_empty
  | rel R ts | nrel R ts =>
    exact (Set.finite_singleton _).union (Set.finite_iUnion fun i => symT_finite _)
  | and A B hA hB | or A B hA hB => exact hA.union hB
  | all A h | ex A h => exact h

@[simp] theorem Fm.sym_neg (A : Fm L n) : A.neg.sym = A.sym := by
  induction A <;> simp_all [Fm.neg, Fm.sym]

theorem symT_sub (σ : Fin n → Tm L m) (t : Tm L n) :
    symT (subT σ t) ⊆ symT t ∪ ⋃ i, symT (σ i) := by
  induction t with
  | var a =>
    rcases a with k | i
    · exact Set.subset_union_left
    · exact Set.subset_union_of_subset_right (Set.subset_iUnion (fun i => symT (σ i)) i) _
  | func f ts ih =>
    rintro s (h | h)
    · exact .inl (.inl h)
    · obtain ⟨i, h⟩ := Set.mem_iUnion.1 h
      exact (ih i h).imp (fun h => .inr (Set.mem_iUnion.2 ⟨i, h⟩)) id

theorem symT_up (σ : Fin n → Tm L m) : (⋃ i, symT (up σ i)) ⊆ ⋃ i, symT (σ i) := by
  refine Set.iUnion_subset fun i => ?_
  induction i using Fin.lastCases with
  | last => simp [up, symT]
  | cast i =>
    simp only [up, Fin.snoc_castSucc]
    refine (symT_sub _ _).trans (Set.union_subset (Set.subset_iUnion (fun i => symT (σ i)) i) ?_)
    simp [symT]

theorem Fm.sym_sub (A : Fm L n) : ∀ {m : ℕ} (σ : Fin n → Tm L m),
    (A.sub σ).sym ⊆ A.sym ∪ ⋃ i, symT (σ i) := by
  induction A with
  | top | bot => intro m σ; simp [Fm.sub, Fm.sym]
  | rel R ts | nrel R ts =>
    rintro m σ s (h | h)
    · exact .inl (.inl h)
    · obtain ⟨i, h⟩ := Set.mem_iUnion.1 h
      exact (symT_sub σ _ h).imp (fun h => .inr (Set.mem_iUnion.2 ⟨i, h⟩)) id
  | and A B hA hB | or A B hA hB =>
    rintro m σ s (h | h)
    · exact (hA σ h).imp .inl id
    · exact (hB σ h).imp .inr id
  | all A h | ex A h =>
    exact fun σ s hs => (h (up σ) hs).imp id fun h => symT_up σ h

theorem Fm.sym_inst (A : Fm L 1) (t : Tm L 0) : (A.inst t).sym ⊆ A.sym ∪ symT t := by
  simpa only [Fm.inst, Set.iUnion_const] using A.sym_sub fun _ => t

/-! ### Truth -/

section Truth
variable {M : Type w}

/-- The value of a term in the structure `S`; `e` interprets the parameters. -/
def val (S : L.Structure M) (e : ℕ → M) (x : Fin n → M) (t : Tm L n) : M :=
  t.realize (Sum.elim e x)

/-- Truth of a formula in the structure `S`; `e` interprets the parameters, `x` the variables. -/
def Fm.Holds (S : L.Structure M) (e : ℕ → M) : {n : ℕ} → (Fin n → M) → Fm L n → Prop
  | _, _, .top => True
  | _, _, .bot => False
  | _, x, .rel R ts => S.RelMap R fun i => val S e x (ts i)
  | _, x, .nrel R ts => ¬ S.RelMap R fun i => val S e x (ts i)
  | _, x, .and A B => A.Holds S e x ∧ B.Holds S e x
  | _, x, .or A B => A.Holds S e x ∨ B.Holds S e x
  | _, x, .all A => ∀ a : M, A.Holds S e (Fin.snoc x a)
  | _, x, .ex A => ∃ a : M, A.Holds S e (Fin.snoc x a)

/-- Truth of a closed formula. -/
abbrev Fm.True (S : L.Structure M) (e : ℕ → M) (A : Fm L 0) : Prop := A.Holds S e ![]

theorem Fm.holds_neg (S : L.Structure M) (e : ℕ → M) (A : Fm L n) (x : Fin n → M) :
    A.neg.Holds S e x ↔ ¬ A.Holds S e x := by
  induction A <;> simp_all [Fm.neg, Fm.Holds, -not_and, not_and_or]

theorem val_sub (S : L.Structure M) (e : ℕ → M) (σ : Fin n → Tm L m) (x : Fin m → M)
    (t : Tm L n) : val S e x (subT σ t) = val S e (fun i => val S e x (σ i)) t := by
  unfold val subT
  rw [Language.Term.realize_subst]
  congr 1
  ext a
  rcases a with k | i <;> rfl

theorem val_up (S : L.Structure M) (e : ℕ → M) (σ : Fin n → Tm L m) (x : Fin m → M) (a : M) :
    (fun i => val S e (Fin.snoc x a : Fin (m + 1) → M) (up σ i))
      = Fin.snoc (fun i => val S e x (σ i)) a := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [up, val]
  | cast i =>
    simp only [up, Fin.snoc_castSucc, val_sub]
    congr 1
    ext j
    simp [val]

theorem Fm.holds_sub (S : L.Structure M) (e : ℕ → M) (A : Fm L n) :
    ∀ {m : ℕ} (σ : Fin n → Tm L m) (x : Fin m → M),
      (A.sub σ).Holds S e x ↔ A.Holds S e fun i => val S e x (σ i) := by
  induction A with
  | top | bot => intros; rfl
  | rel R ts | nrel R ts => intros; simp only [Fm.sub, Fm.Holds, val_sub]
  | and A B hA hB | or A B hA hB => intros; simp only [Fm.sub, Fm.Holds, hA, hB]
  | all A h | ex A h => intros; simp only [Fm.sub, Fm.Holds, h, val_up]

theorem Fm.true_inst (S : L.Structure M) (e : ℕ → M) (A : Fm L 1) (t : Tm L 0) :
    (A.inst t).True S e ↔ A.Holds S e (Fin.snoc ![] (val S e ![] t)) := by
  rw [Fm.inst, Fm.True, Fm.holds_sub]
  have : (fun _ : Fin 1 => val S e ![] t) = Fin.snoc ![] (val S e ![] t) := by
    ext i; fin_cases i; rfl
  rw [this]

/-- Two interpretations on the same set agree at a symbol. -/
def Same (S : L.Structure M) (e : ℕ → M) (S' : L.Structure M) (e' : ℕ → M) : Sym L → Prop
  | .rel R => ∀ a, S.RelMap R a ↔ S'.RelMap R a
  | .fn f => ∀ a, S.funMap f a = S'.funMap f a
  | .par k => e k = e' k

theorem val_congr {S S' : L.Structure M} {e e' : ℕ → M} (x : Fin n → M) (t : Tm L n)
    (h : ∀ s ∈ symT t, Same S e S' e' s) : val S e x t = val S' e' x t := by
  induction t with
  | var a =>
    rcases a with k | i
    · exact h (.par k) rfl
    · rfl
  | func f ts ih =>
    have h1 : (fun i => val S e x (ts i)) = fun i => val S' e' x (ts i) :=
      funext fun i => ih i fun s hs => h s (.inr (Set.mem_iUnion.2 ⟨i, hs⟩))
    change S.funMap f (fun i => val S e x (ts i)) = S'.funMap f fun i => val S' e' x (ts i)
    rw [h1]
    exact h (.fn f) (.inl rfl) _

/-- Truth depends only on the symbols that occur. -/
theorem Fm.holds_congr {S S' : L.Structure M} {e e' : ℕ → M} (A : Fm L n) (x : Fin n → M)
    (h : ∀ s ∈ A.sym, Same S e S' e' s) : A.Holds S e x ↔ A.Holds S' e' x := by
  induction A with
  | top | bot => rfl
  | rel R ts | nrel R ts =>
    have h1 : (fun i => val S e x (ts i)) = fun i => val S' e' x (ts i) :=
      funext fun i => val_congr x _ fun s hs => h s (.inr (Set.mem_iUnion.2 ⟨i, hs⟩))
    simp only [Fm.Holds, h1, h (.rel R) (.inl rfl) _]
  | and A B hA hB | or A B hA hB =>
    simp only [Fm.Holds, hA x fun s hs => h s (.inl hs), hB x fun s hs => h s (.inr hs)]
  | all A ih | ex A ih => simp only [Fm.Holds, fun a => ih (Fin.snoc x a) h]

end Truth

/-! ### Sequents and derivations -/

/-- A sequent is a finite set of closed formulas, read as their disjunction. -/
abbrev Sequent (L : Language.{u, v}) := Finset (Fm L 0)

/-- Some formula of the set is true. -/
def TrueSeq {M : Type w} (S : L.Structure M) (e : ℕ → M) (Γ : Set (Fm L 0)) : Prop :=
  ∃ F ∈ Γ, F.True S e

/-- The sequent is true in all structures (nonempty, for the language with the parameters). -/
def Valid (Γ : Set (Fm L 0)) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] (S : L.Structure M) (e : ℕ → M), TrueSeq S e Γ

/-- The parameter `c` does not occur in the sequent. -/
def Fresh (c : ℕ) (Γ : Sequent L) : Prop := ∀ F ∈ Γ, Sym.par c ∉ F.sym

/-- Derivations. The cut is allowed only if `cut` holds. -/
inductive Deriv (cut : Prop) : Sequent L → Type (max u v)
  | top (Γ : Sequent L) : Deriv cut (insert .top Γ)
  | ax (Γ : Sequent L) {k} (R : L.Relations k) (ts : Fin k → Tm L 0) :
      Deriv cut (insert (.rel R ts) (insert (.nrel R ts) Γ))
  | and (Γ : Sequent L) (A B : Fm L 0) : Deriv cut (insert A Γ) → Deriv cut (insert B Γ) →
      Deriv cut (insert (.and A B) Γ)
  | or (Γ : Sequent L) (A B : Fm L 0) : Deriv cut (insert A (insert B Γ)) → Deriv cut (insert (.or A B) Γ)
  | all (Γ : Sequent L) (A : Fm L 1) (c : ℕ) (hΓ : Fresh c Γ) (hA : Sym.par c ∉ A.sym) :
      Deriv cut (insert (A.inst (par c)) Γ) → Deriv cut (insert (.all A) Γ)
  | ex (Γ : Sequent L) (A : Fm L 1) (t : Tm L 0) :
      Deriv cut (insert (A.inst t) Γ) → Deriv cut (insert (.ex A) Γ)
  | cut (Γ : Sequent L) (A : Fm L 0) (h : cut) : Deriv cut (insert A Γ) → Deriv cut (insert A.neg Γ) → Deriv cut Γ

/-- The sequent occurs in the derivation. -/
def Deriv.Occurs {cut : Prop} (Δ : Sequent L) : {Γ : Sequent L} → Deriv cut Γ → Prop
  | _, .top Γ => Δ = insert .top Γ
  | _, .ax Γ R ts => Δ = insert (.rel R ts) (insert (.nrel R ts) Γ)
  | _, .and Γ A B d₁ d₂ => Δ = insert (.and A B) Γ ∨ d₁.Occurs Δ ∨ d₂.Occurs Δ
  | _, .or Γ A B d => Δ = insert (.or A B) Γ ∨ d.Occurs Δ
  | _, .all Γ A _ _ _ d => Δ = insert (.all A) Γ ∨ d.Occurs Δ
  | _, .ex Γ A _ d => Δ = insert (.ex A) Γ ∨ d.Occurs Δ
  | _, .cut Γ _ _ d₁ d₂ => Δ = Γ ∨ d₁.Occurs Δ ∨ d₂.Occurs Δ

/-- Provable without the cut. -/
def CutFree (Γ : Sequent L) : Prop := Nonempty (Deriv False Γ)

/-- Provable, where the cut may be used. -/
def Provable (Γ : Sequent L) : Prop := Nonempty (Deriv True Γ)

/-- `Part H F`: the formula `H`, possibly with free variables, is a part of `F`. -/
inductive Part {m : ℕ} (H : Fm L m) : {n : ℕ} → Fm L n → Prop
  | refl : Part H H
  | andL {n : ℕ} {A B : Fm L n} : Part H A → Part H (.and A B)
  | andR {n : ℕ} {A B : Fm L n} : Part H B → Part H (.and A B)
  | orL {n : ℕ} {A B : Fm L n} : Part H A → Part H (.or A B)
  | orR {n : ℕ} {A B : Fm L n} : Part H B → Part H (.or A B)
  | all {n : ℕ} {A : Fm L (n + 1)} : Part H A → Part H (.all A)
  | ex {n : ℕ} {A : Fm L (n + 1)} : Part H A → Part H (.ex A)

/-- `F` arises from a part of a formula of `Γ` by inserting closed terms for the variables. -/
def FromPart (Γ : Sequent L) (F : Fm L 0) : Prop :=
  ∃ G ∈ Γ, ∃ (m : ℕ) (H : Fm L m) (σ : Fin m → Tm L 0), Part H G ∧ F = H.sub σ

end Arche.Lessons.ProofTheory.Sequents

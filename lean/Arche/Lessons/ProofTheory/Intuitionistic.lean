import Mathlib.ModelTheory.Semantics
import Mathlib.Tactic

/-!
The definitions of `logic.proof-theory.intuitionistic`: formulas without equality over an arbitrary
first-order language, substitution, and intuitionistic and classical natural deduction.

Terms are Mathlib's `L.Term ℕ`: they contain the variables `0, 1, 2, …`, constants and function
symbols. Bound variables are counted from the inside (de Bruijn): in `all A` and `ex A` the variable
`0` of `A` is the bound one, and the variable `n + 1` of `A` is the variable `n` outside. The rules with
a condition "`y` is not free" are stated for this notation, and `Ded.allI_var`, `Ded.exE_var` prove
them in the form of the text.
-/
namespace Arche.Lessons.ProofTheory.Intuitionistic

open FirstOrder
universe u v w

variable {L : Language.{u,v}}

/-- Put `a` in front of a sequence. -/
def scons {α : Type*} (a : α) (s : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => s n

@[simp] lemma scons_zero {α : Type*} (a : α) (s : ℕ → α) : scons a s 0 = a := rfl
@[simp] lemma scons_succ {α : Type*} (a : α) (s : ℕ → α) (n : ℕ) : scons a s (n+1) = s n := rfl

/-! ### Terms -/

/-- The variable `n` occurs in the term. -/
def occ (n : ℕ) : L.Term ℕ → Prop
  | .var m => m = n
  | .func _ ts => ∃ i, occ n (ts i)

/-- All variables are raised by one. -/
def shift (t : L.Term ℕ) : L.Term ℕ := t.subst fun n => .var (n+1)

/-- A closed term as a term. Closed terms are the terms without variables. -/
def emb (t : L.Term Empty) : L.Term ℕ := t.relabel Empty.elim

lemma tsubst_congr {σ τ : ℕ → L.Term ℕ} (t : L.Term ℕ) (h : ∀ n, occ n t → σ n = τ n) :
    t.subst σ = t.subst τ := by
  induction t with
  | var m => exact h m rfl
  | func f ts ih =>
    simp only [Language.Term.subst]
    congr 1
    funext i
    exact ih i fun n hn => h n ⟨i, hn⟩

lemma tsubst_var (t : L.Term ℕ) : t.subst .var = t := by
  induction t with
  | var m => rfl
  | func f ts ih => simp only [Language.Term.subst, ih]

lemma tsubst_tsubst (σ τ : ℕ → L.Term ℕ) (t : L.Term ℕ) :
    (t.subst σ).subst τ = t.subst fun n => (σ n).subst τ := by
  induction t with
  | var m => rfl
  | func f ts ih => simp only [Language.Term.subst, ih]

@[simp] lemma emb_subst (σ : ℕ → L.Term ℕ) (t : L.Term Empty) : (emb t).subst σ = emb t := by
  induction t with
  | var m => exact m.elim
  | func f ts ih =>
    simp only [emb, Language.Term.relabel, Language.Term.subst] at ih ⊢
    simp only [ih]

lemma not_occ_emb (n : ℕ) (t : L.Term Empty) : ¬ occ n (emb t) := by
  induction t with
  | var m => exact m.elim
  | func f ts ih => rintro ⟨i, hi⟩; exact ih i hi

/-! ### Formulas -/

/-- Formulas without equality. -/
inductive Form (L : Language.{u,v}) : Type (max u v)
  | atom {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term ℕ) : Form L
  | bot : Form L
  | and : Form L → Form L → Form L
  | or : Form L → Form L → Form L
  | imp : Form L → Form L → Form L
  | all : Form L → Form L
  | ex : Form L → Form L

namespace Form

/-- `¬A` is `A → ⊥`. -/
abbrev neg (A : Form L) : Form L := imp A bot

/-- The variable `n` is free in the formula. -/
def Free : ℕ → Form L → Prop
  | n, atom _ ts => ∃ i, occ n (ts i)
  | _, bot => False
  | n, and A B | n, or A B | n, imp A B => Free n A ∨ Free n B
  | n, all A | n, ex A => Free (n+1) A

def Closed (A : Form L) : Prop := ∀ n, ¬ A.Free n

/-- A substitution under a quantifier. -/
def up (σ : ℕ → L.Term ℕ) : ℕ → L.Term ℕ := scons (.var 0) fun n => shift (σ n)

/-- Simultaneous substitution of terms for the free variables. -/
def subst : (ℕ → L.Term ℕ) → Form L → Form L
  | σ, atom R ts => atom R fun i => (ts i).subst σ
  | _, bot => bot
  | σ, and A B => and (subst σ A) (subst σ B)
  | σ, or A B => or (subst σ A) (subst σ B)
  | σ, imp A B => imp (subst σ A) (subst σ B)
  | σ, all A => all (subst (up σ) A)
  | σ, ex A => ex (subst (up σ) A)

/-- All free variables are raised by one, so that `0` is a new variable. -/
abbrev lift (A : Form L) : Form L := A.subst fun n => .var (n+1)

/-- `A(t)`: the variable `0` of `A` is replaced by `t`. -/
abbrev inst (A : Form L) (t : L.Term ℕ) : Form L := A.subst (scons t .var)

lemma up_var : up (.var : ℕ → L.Term ℕ) = .var := by
  funext n
  cases n <;> rfl

lemma subst_congr {σ τ : ℕ → L.Term ℕ} (A : Form L) (h : ∀ n, A.Free n → σ n = τ n) :
    A.subst σ = A.subst τ := by
  have key : ∀ {σ τ : ℕ → L.Term ℕ} (A : Form L), (∀ n, A.Free (n+1) → σ n = τ n) →
      ∀ n, A.Free n → up σ n = up τ n := by
    intro σ τ A h n hn
    cases n with
    | zero => rfl
    | succ n => exact congrArg shift (h n hn)
  induction A generalizing σ τ with
  | atom R ts =>
    simp only [subst]
    congr 1
    funext i
    exact tsubst_congr _ fun n hn => h n ⟨i, hn⟩
  | bot => rfl
  | and A B ha hb | or A B ha hb | imp A B ha hb =>
    simp only [subst]
    rw [ha fun n hn => h n (.inl hn), hb fun n hn => h n (.inr hn)]
  | all A ih | ex A ih =>
    simp only [subst]
    rw [ih (key A h)]

lemma subst_var (A : Form L) : A.subst .var = A := by
  induction A with
  | atom R ts => simp only [subst, tsubst_var]
  | bot => rfl
  | and A B ha hb | or A B ha hb | imp A B ha hb => simp only [subst, ha, hb]
  | all A ih | ex A ih => simp only [subst, up_var, ih]

lemma subst_closed {A : Form L} (h : A.Closed) (σ : ℕ → L.Term ℕ) : A.subst σ = A :=
  (subst_congr A fun n hn => (h n hn).elim).trans A.subst_var

lemma subst_subst (σ τ : ℕ → L.Term ℕ) (A : Form L) :
    (A.subst σ).subst τ = A.subst fun n => (σ n).subst τ := by
  have key : ∀ σ τ : ℕ → L.Term ℕ,
      (fun n => (up σ n).subst (up τ)) = up fun n => (σ n).subst τ := by
    intro σ τ
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [up, scons_succ, shift, tsubst_tsubst]
      rfl
  induction A generalizing σ τ with
  | atom R ts => simp only [subst, tsubst_tsubst]
  | bot => rfl
  | and A B ha hb | or A B ha hb | imp A B ha hb => simp only [subst, ha, hb]
  | all A ih | ex A ih => simp only [subst, ih, key]

lemma lift_subst_up (σ : ℕ → L.Term ℕ) (A : Form L) :
    A.lift.subst (up σ) = (A.subst σ).lift := by
  simp only [lift, subst_subst]
  rfl

lemma lift_inst (A : Form L) (t : L.Term ℕ) : A.lift.inst t = A := by
  simp only [lift, inst, subst_subst]
  exact A.subst_var

/-- Substitute for all free variables at once, in the scope of a quantifier. -/
lemma subst_up_inst (σ : ℕ → L.Term ℕ) (A : Form L) (t : L.Term ℕ) :
    (A.subst (up σ)).inst t = A.subst (scons t σ) := by
  simp only [inst, subst_subst]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [up, scons_succ, shift, tsubst_tsubst]
    exact tsubst_var _

lemma inst_subst (σ : ℕ → L.Term ℕ) (A : Form L) (t : L.Term ℕ) :
    (A.inst t).subst σ = (A.subst (up σ)).inst (t.subst σ) := by
  rw [subst_up_inst, inst, subst_subst]
  congr 1
  funext n
  cases n <;> rfl

end Form

open Form

/-! ### Deduction -/

/-- Natural deduction from a set of assumptions. `Ded False` has the intuitionistic rules. In `Ded True`
the classical rule is available too. -/
inductive Ded (c : Prop) : Set (Form L) → Form L → Prop
  | ax {Γ A} : A ∈ Γ → Ded c Γ A
  | impI {Γ A B} : Ded c (insert A Γ) B → Ded c Γ (imp A B)
  | impE {Γ A B} : Ded c Γ (imp A B) → Ded c Γ A → Ded c Γ B
  | andI {Γ A B} : Ded c Γ A → Ded c Γ B → Ded c Γ (and A B)
  | andL {Γ A B} : Ded c Γ (and A B) → Ded c Γ A
  | andR {Γ A B} : Ded c Γ (and A B) → Ded c Γ B
  | orL {Γ A B} : Ded c Γ A → Ded c Γ (or A B)
  | orR {Γ A B} : Ded c Γ B → Ded c Γ (or A B)
  | orE {Γ A B C} : Ded c Γ (or A B) → Ded c (insert A Γ) C → Ded c (insert B Γ) C → Ded c Γ C
  | botE {Γ A} : Ded c Γ bot → Ded c Γ A
  | allI {Γ A} : Ded c (lift '' Γ) A → Ded c Γ (all A)
  | allE {Γ A} (t : L.Term ℕ) : Ded c Γ (all A) → Ded c Γ (A.inst t)
  | exI {Γ A} (t : L.Term ℕ) : Ded c Γ (A.inst t) → Ded c Γ (ex A)
  | exE {Γ A C} : Ded c Γ (ex A) → Ded c (insert A (lift '' Γ)) C.lift → Ded c Γ C
  | dne {Γ A} : c → Ded c Γ (neg (neg A)) → Ded c Γ A

@[inherit_doc] scoped notation:45 Γ " ⊢ᵢ " A => Ded False Γ A
@[inherit_doc] scoped notation:45 Γ " ⊢c " A => Ded True Γ A

namespace Ded
variable {c : Prop} {Γ Δ : Set (Form L)} {A B C : Form L}

lemma weaken (h : Ded c Γ A) (s : Γ ⊆ Δ) : Ded c Δ A := by
  induction h generalizing Δ with
  | ax h => exact ax (s h)
  | impI _ ih => exact impI (ih (Set.insert_subset_insert s))
  | impE _ _ i j => exact impE (i s) (j s)
  | andI _ _ i j => exact andI (i s) (j s)
  | andL _ i => exact andL (i s)
  | andR _ i => exact andR (i s)
  | orL _ i => exact orL (i s)
  | orR _ i => exact orR (i s)
  | orE _ _ _ i j k =>
    exact orE (i s) (j (Set.insert_subset_insert s)) (k (Set.insert_subset_insert s))
  | botE _ i => exact botE (i s)
  | allI _ i => exact allI (i (Set.image_mono s))
  | allE t _ i => exact allE t (i s)
  | exI t _ i => exact exI t (i s)
  | exE _ _ i j => exact exE (i s) (j (Set.insert_subset_insert (Set.image_mono s)))
  | dne hc _ i => exact dne hc (i s)

lemma lift_image_subst (σ : ℕ → L.Term ℕ) (Γ : Set (Form L)) :
    subst (up σ) '' (lift '' Γ) = lift '' (subst σ '' Γ) := by
  simp only [Set.image_image, lift_subst_up]

/-- Terms may be inserted for the free variables of a deduction. -/
lemma substitute (h : Ded c Γ A) (σ : ℕ → L.Term ℕ) : Ded c (subst σ '' Γ) (A.subst σ) := by
  induction h generalizing σ with
  | ax h => exact ax ⟨_, h, rfl⟩
  | impI _ ih => exact impI (by simpa only [Set.image_insert_eq] using ih σ)
  | impE _ _ i j => exact impE (i σ) (j σ)
  | andI _ _ i j => exact andI (i σ) (j σ)
  | andL _ i => exact andL (i σ)
  | andR _ i => exact andR (i σ)
  | orL _ i => exact orL (i σ)
  | orR _ i => exact orR (i σ)
  | orE _ _ _ i j k =>
    exact orE (i σ) (by simpa only [Set.image_insert_eq] using j σ)
      (by simpa only [Set.image_insert_eq] using k σ)
  | botE _ i => exact botE (i σ)
  | allI _ i => exact allI (by simpa only [lift_image_subst] using i (up σ))
  | allE t _ i => rw [inst_subst]; exact allE _ (i σ)
  | exI t _ i => exact exI (t.subst σ) (by rw [← inst_subst]; exact i σ)
  | exE _ _ i j =>
    refine exE (i σ) ?_
    have := j (up σ)
    rwa [Set.image_insert_eq, lift_image_subst, lift_subst_up] at this
  | dne hc _ i => exact dne hc (i σ)

/-- Assumptions may be replaced by deductions of them. -/
lemma cut (h : Ded c Γ A) (s : ∀ B ∈ Γ, Ded c Δ B) : Ded c Δ A := by
  have ins : ∀ {Γ Δ : Set (Form L)} {A : Form L}, (∀ B ∈ Γ, Ded c Δ B) →
      ∀ B ∈ insert A Γ, Ded c (insert A Δ) B := by
    rintro Γ Δ A s B (rfl | h)
    · exact ax (Set.mem_insert _ _)
    · exact (s B h).weaken (Set.subset_insert _ _)
  have lif : ∀ {Γ Δ : Set (Form L)}, (∀ B ∈ Γ, Ded c Δ B) →
      ∀ B ∈ lift '' Γ, Ded c (lift '' Δ) B := by
    rintro Γ Δ s _ ⟨B, h, rfl⟩
    exact (s B h).substitute _
  induction h generalizing Δ with
  | ax h => exact s _ h
  | impI _ ih => exact impI (ih (ins s))
  | impE _ _ i j => exact impE (i s) (j s)
  | andI _ _ i j => exact andI (i s) (j s)
  | andL _ i => exact andL (i s)
  | andR _ i => exact andR (i s)
  | orL _ i => exact orL (i s)
  | orR _ i => exact orR (i s)
  | orE _ _ _ i j k => exact orE (i s) (j (ins s)) (k (ins s))
  | botE _ i => exact botE (i s)
  | allI _ i => exact allI (i (lif s))
  | allE t _ i => exact allE t (i s)
  | exI t _ i => exact exI t (i s)
  | exE _ _ i j => exact exE (i s) (j (ins (lif s)))
  | dne hc _ i => exact dne hc (i s)

/-- Every intuitionistic deduction is a classical one. -/
lemma classical (h : Γ ⊢ᵢ A) : Γ ⊢c A := by
  induction h with
  | ax h => exact ax h
  | impI _ ih => exact impI ih
  | impE _ _ i j => exact impE i j
  | andI _ _ i j => exact andI i j
  | andL _ i => exact andL i
  | andR _ i => exact andR i
  | orL _ i => exact orL i
  | orR _ i => exact orR i
  | orE _ _ _ i j k => exact orE i j k
  | botE _ i => exact botE i
  | allI _ i => exact allI i
  | allE t _ i => exact allE t i
  | exI t _ i => exact exI t i
  | exE _ _ i j => exact exE i j
  | dne hc _ i => exact hc.elim

/-! ### The rules with a named variable -/

/-- The variable `y` becomes `0`, all others are raised. -/
def rename (y n : ℕ) : L.Term ℕ := if n = y then .var 0 else .var (n+1)

lemma rename_lift {y : ℕ} (h : ¬ A.Free y) : A.subst (rename y) = A.lift :=
  subst_congr A fun n hn => by
    have : n ≠ y := by rintro rfl; exact h hn
    simp only [rename, this, ↓reduceIte]

lemma rename_image {y : ℕ} (h : ∀ B ∈ Γ, ¬ B.Free y) : subst (rename y) '' Γ = lift '' Γ :=
  Set.image_congr fun B hB => rename_lift (h B hB)

lemma rename_inst {y : ℕ} (h : ¬ (all A).Free y) : (A.inst (.var y)).subst (rename y) = A := by
  rw [inst, subst_subst]
  refine (subst_congr A fun n hn => ?_).trans A.subst_var
  cases n with
  | zero => simp only [scons, Language.Term.subst, rename, ↓reduceIte]
  | succ n =>
    have : n ≠ y := by rintro rfl; exact h hn
    simp only [scons, Language.Term.subst, rename, this, ↓reduceIte]

/-- The introduction of `∀` as in the text: from `Γ ⊢ A(y)` follows `Γ ⊢ ∀x A(x)` if `y` is not free in
`Γ` or `∀x A(x)`. -/
theorem allI_var {y : ℕ} (hΓ : ∀ B ∈ Γ, ¬ B.Free y) (hA : ¬ (all A).Free y)
    (h : Ded c Γ (A.inst (.var y))) : Ded c Γ (all A) := by
  have := h.substitute (rename y)
  rw [rename_image hΓ, rename_inst hA] at this
  exact allI this

/-- The use of `∃` as in the text: from `Γ ⊢ ∃x A(x)` and `Γ, A(y) ⊢ C` follows `Γ ⊢ C` if `y` is not
free in `Γ`, `C` or `∃x A(x)`. -/
theorem exE_var {y : ℕ} (hΓ : ∀ B ∈ Γ, ¬ B.Free y) (hC : ¬ C.Free y) (hA : ¬ (ex A).Free y)
    (h : Ded c Γ (ex A)) (h' : Ded c (insert (A.inst (.var y)) Γ) C) : Ded c Γ C := by
  have := h'.substitute (rename y)
  rw [Set.image_insert_eq, rename_image hΓ, rename_inst hA, rename_lift hC] at this
  exact exE h this

end Ded

/-! ### Truth in structures -/

section Truth
variable {M : Type w} [L.Structure M]

/-- Truth in a structure when the variable `n` denotes `v n`. -/
def Form.Holds : (ℕ → M) → Form L → Prop
  | v, atom R ts => Language.Structure.RelMap R fun i => (ts i).realize v
  | _, bot => False
  | v, and A B => Holds v A ∧ Holds v B
  | v, or A B => Holds v A ∨ Holds v B
  | v, imp A B => Holds v A → Holds v B
  | v, all A => ∀ m, Holds (scons m v) A
  | v, ex A => ∃ m, Holds (scons m v) A

lemma holds_subst (σ : ℕ → L.Term ℕ) (A : Form L) (v : ℕ → M) :
    (A.subst σ).Holds v ↔ A.Holds fun n => (σ n).realize v := by
  have key : ∀ (σ : ℕ → L.Term ℕ) (v : ℕ → M) (m : M),
      (fun n => (up σ n).realize (scons m v)) = scons m fun n => (σ n).realize v := by
    intro σ v m
    funext n
    cases n with
    | zero => rfl
    | succ n => simp only [up, scons_succ, shift, Language.Term.realize_subst]; rfl
  induction A generalizing σ v with
  | atom R ts => simp only [subst, Holds, Language.Term.realize_subst]
  | bot => rfl
  | and A B ha hb | or A B ha hb | imp A B ha hb => simp only [subst, Holds, ha, hb]
  | all A ih | ex A ih => simp only [subst, Holds, ih, key]

lemma holds_inst (A : Form L) (t : L.Term ℕ) (v : ℕ → M) :
    (A.inst t).Holds v ↔ A.Holds (scons (t.realize v) v) := by
  rw [holds_subst]
  apply iff_of_eq
  congr 1
  funext n
  cases n <;> rfl

lemma holds_lift (A : Form L) (m : M) (v : ℕ → M) : A.lift.Holds (scons m v) ↔ A.Holds v :=
  holds_subst _ _ _

/-- What is deduced is true in every structure in which the assumptions are true. -/
theorem sound {c : Prop} {Γ : Set (Form L)} {A : Form L} (h : Ded c Γ A) (v : ℕ → M)
    (hv : ∀ B ∈ Γ, B.Holds v) : A.Holds v := by
  have lif : ∀ {Γ : Set (Form L)} {v : ℕ → M} (m : M), (∀ B ∈ Γ, B.Holds v) →
      ∀ B ∈ lift '' Γ, B.Holds (scons m v) := by
    rintro Γ v m h _ ⟨B, hB, rfl⟩
    exact (holds_lift B m v).2 (h B hB)
  induction h generalizing v with
  | ax h => exact hv _ h
  | impI _ ih => exact fun a => ih v (Set.forall_mem_insert.2 ⟨a, hv⟩)
  | impE _ _ i j => exact i v hv (j v hv)
  | andI _ _ i j => exact ⟨i v hv, j v hv⟩
  | andL _ i => exact (i v hv).1
  | andR _ i => exact (i v hv).2
  | orL _ i => exact .inl (i v hv)
  | orR _ i => exact .inr (i v hv)
  | orE _ _ _ i j k =>
    exact (i v hv).elim (fun a => j v (Set.forall_mem_insert.2 ⟨a, hv⟩))
      fun b => k v (Set.forall_mem_insert.2 ⟨b, hv⟩)
  | botE _ i => exact (i v hv).elim
  | allI _ i => exact fun m => i _ (lif m hv)
  | allE t _ i => exact (holds_inst _ _ _).2 (i v hv _)
  | exI t _ i => exact ⟨_, (holds_inst _ _ _).1 (i v hv)⟩
  | exE _ _ i j =>
    obtain ⟨m, hm⟩ := i v hv
    exact (holds_lift _ m v).1 (j _ (Set.forall_mem_insert.2 ⟨hm, lif m hv⟩))
  | dne _ _ i => exact not_not.1 (i v hv)

end Truth

/-- `⊥` is false in every structure, so it has no deduction without assumptions. -/
theorem not_bot {c : Prop} : ¬ Ded c (∅ : Set (Form L)) bot := by
  intro h
  let _ : L.Structure PUnit.{1} := ⟨fun _ _ => ⟨⟩, fun _ _ => False⟩
  exact sound (M := PUnit.{1}) h (fun _ => ⟨⟩) (by simp)

end Arche.Lessons.ProofTheory.Intuitionistic

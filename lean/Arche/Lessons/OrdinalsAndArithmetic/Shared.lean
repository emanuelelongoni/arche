import Mathlib.Tactic
import Arche.Lessons.Undecidable.Ackermann

/-!
# Peano arithmetic with symbols for the primitive recursive functions

The definitions of `logic.proof-theory.arithmetic` and of the finite calculus of
`logic.proof-theory.calculus`, and closed formulas up to closed terms of the same value.
-/

namespace Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Undecidable.Ackermann (Args loop PR)

/-! ### Symbols, terms and formulas -/

/-- One symbol for each way to build a primitive recursive function. -/
inductive Sym : ℕ → Type
  | zero : Sym 0
  | succ : Sym 1
  | proj {k} (i : Fin k) : Sym k
  | comp {k r} (f : Sym r) (u : Fin r → Sym k) : Sym k
  | prec {k} (g : Sym k) (h : Sym (k + 2)) : Sym (k + 1)

/-- The function of a symbol. The recursion runs over the first argument. -/
def Sym.ev : {k : ℕ} → Sym k → Args k → ℕ
  | _, .zero, _ => 0
  | _, .succ, x => x 0 + 1
  | _, .proj i, x => x i
  | _, .comp f u, x => f.ev fun j => (u j).ev x
  | _, .prec g h, x => loop g.ev h.ev (Fin.tail x) (x 0)

lemma Sym.pr {k : ℕ} (f : Sym k) : PR f.ev := by
  induction f with
  | zero => exact .zero
  | succ => exact .succ
  | proj i => exact .proj i
  | comp f u hf hu => exact .comp (u := fun j => (u j).ev) hf hu
  | prec g h hg hh => exact .recn hg hh

inductive Tm (X : Type) : Type
  | var (x : X) : Tm X
  | app {k : ℕ} (f : Sym k) (a : Fin k → Tm X) : Tm X

namespace Tm
variable {X Y Z : Type}

def ev (e : X → ℕ) : Tm X → ℕ
  | .var x => e x
  | .app f a => f.ev fun i => (a i).ev e

def bind (σ : X → Tm Y) : Tm X → Tm Y
  | .var x => σ x
  | .app f a => .app f fun i => (a i).bind σ

def zero : Tm X := .app .zero Fin.elim0
def succ (t : Tm X) : Tm X := .app .succ fun _ => t

/-- The numeral `S(S(⋯0))`. -/
def num : ℕ → Tm X
  | 0 => zero
  | n + 1 => succ (num n)

@[simp] lemma ev_num (e : X → ℕ) : ∀ n, (num n : Tm X).ev e = n
  | 0 => rfl
  | n + 1 => by simp only [num, succ, ev, Sym.ev, ev_num e n]

@[simp] lemma ev_bind (σ : X → Tm Y) (e : Y → ℕ) (t : Tm X) :
    (t.bind σ).ev e = t.ev fun x => (σ x).ev e := by
  induction t with
  | var x => rfl
  | app f a ih => simp only [bind, ev, ih]

lemma bind_bind (σ : X → Tm Y) (τ : Y → Tm Z) (t : Tm X) :
    (t.bind σ).bind τ = t.bind fun x => (σ x).bind τ := by
  induction t with
  | var x => rfl
  | app f a ih => simp only [bind, ih]

lemma bind_var (t : Tm X) : t.bind .var = t := by
  induction t with
  | var x => rfl
  | app f a ih => simp only [bind, ih]

/-- `x` occurs in the term. -/
def has (x : X) : Tm X → Prop
  | .var y => y = x
  | .app _ a => ∃ i, (a i).has x

lemma bind_congr {σ τ : X → Tm Y} (t : Tm X) (h : ∀ x, t.has x → σ x = τ x) :
    t.bind σ = t.bind τ := by
  induction t with
  | var x => exact h x rfl
  | app f a ih =>
    simp only [bind]
    congr 1; funext i
    exact ih i fun x hx => h x ⟨i, hx⟩
end Tm

/-- Formulas with the free variables `0, …, n - 1` and constants from `P`. The quantifiers bind
the last variable. `P` is empty for `PA` and `ℕ` (the parameters) in the finite calculus. -/
inductive Fm (P : Type) : ℕ → Type
  | eq {n} (s t : Tm (P ⊕ Fin n)) : Fm P n
  | ne {n} (s t : Tm (P ⊕ Fin n)) : Fm P n
  | and {n} (A B : Fm P n) : Fm P n
  | or {n} (A B : Fm P n) : Fm P n
  | all {n} (A : Fm P (n + 1)) : Fm P n
  | ex {n} (A : Fm P (n + 1)) : Fm P n

variable {P Q R : Type} {n m l : ℕ}

/-- Extend an assignment by a value for the last variable. -/
def snoc {α : Type} (e : P ⊕ Fin n → α) (a : α) : P ⊕ Fin (n + 1) → α
  | .inl p => e (.inl p)
  | .inr i => Fin.lastCases (motive := fun _ => α) a (fun j => e (.inr j)) i

@[simp] lemma snoc_inl {α : Type} (e : P ⊕ Fin n → α) (a : α) (p : P) :
    snoc e a (.inl p) = e (.inl p) := rfl
@[simp] lemma snoc_last {α : Type} (e : P ⊕ Fin n → α) (a : α) :
    snoc e a (.inr (Fin.last n)) = a := by simp [snoc]
@[simp] lemma snoc_cast {α : Type} (e : P ⊕ Fin n → α) (a : α) (i : Fin n) :
    snoc e a (.inr i.castSucc) = e (.inr i) := by simp [snoc]

@[elab_as_elim]
lemma snoc_cases {motive : P ⊕ Fin (n + 1) → Prop}
    (h1 : ∀ p, motive (.inl p)) (h2 : motive (.inr (Fin.last n)))
    (h3 : ∀ i : Fin n, motive (.inr i.castSucc)) (x : P ⊕ Fin (n + 1)) : motive x := by
  rcases x with p | i
  · exact h1 p
  · exact Fin.lastCases h2 h3 i

lemma comp_snoc {α β : Type} (f : α → β) (e : P ⊕ Fin n → α) (a : α) :
    (fun x => f (snoc e a x)) = snoc (fun x => f (e x)) (f a) := by
  funext x; refine snoc_cases ?_ ?_ ?_ x <;> simp

/-- Regard a term as one with a further variable. -/
def wk : P ⊕ Fin n → Tm (P ⊕ Fin (n + 1))
  | .inl p => .var (.inl p)
  | .inr i => .var (.inr i.castSucc)

/-- The substitution below a quantifier. -/
def lift (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)) : P ⊕ Fin (n + 1) → Tm (Q ⊕ Fin (m + 1)) :=
  snoc (fun x => (σ x).bind wk) (.var (.inr (Fin.last m)))

namespace Fm

/-- Substitute terms for constants and free variables. -/
def sub : {n m : ℕ} → (P ⊕ Fin n → Tm (Q ⊕ Fin m)) → Fm P n → Fm Q m
  | _, _, σ, .eq s t => .eq (s.bind σ) (t.bind σ)
  | _, _, σ, .ne s t => .ne (s.bind σ) (t.bind σ)
  | _, _, σ, .and A B => .and (A.sub σ) (B.sub σ)
  | _, _, σ, .or A B => .or (A.sub σ) (B.sub σ)
  | _, _, σ, .all A => .all (A.sub (lift σ))
  | _, _, σ, .ex A => .ex (A.sub (lift σ))

/-- The negation, formed by exchanging. -/
def neg : {n : ℕ} → Fm P n → Fm P n
  | _, .eq s t => .ne s t
  | _, .ne s t => .eq s t
  | _, .and A B => .or A.neg B.neg
  | _, .or A B => .and A.neg B.neg
  | _, .all A => .ex A.neg
  | _, .ex A => .all A.neg

def imp (A B : Fm P n) : Fm P n := .or A.neg B

/-- The number of the signs `∧, ∨, ∀, ∃`. -/
def rank : {n : ℕ} → Fm P n → ℕ
  | _, .eq _ _ => 0
  | _, .ne _ _ => 0
  | _, .and A B => A.rank + B.rank + 1
  | _, .or A B => A.rank + B.rank + 1
  | _, .all A => A.rank + 1
  | _, .ex A => A.rank + 1

/-- The parameter or constant `p` occurs. -/
def has (p : P) : {n : ℕ} → Fm P n → Prop
  | _, .eq s t => s.has (.inl p) ∨ t.has (.inl p)
  | _, .ne s t => s.has (.inl p) ∨ t.has (.inl p)
  | _, .and A B => A.has p ∨ B.has p
  | _, .or A B => A.has p ∨ B.has p
  | _, .all A => A.has p
  | _, .ex A => A.has p

lemma lift_bind (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)) (τ : Q ⊕ Fin m → Tm (R ⊕ Fin l)) :
    (fun x => (lift σ x).bind (lift τ)) = lift fun x => (σ x).bind τ := by
  have h : ∀ t : Tm (Q ⊕ Fin m), (t.bind wk).bind (lift τ) = (t.bind τ).bind wk := by
    intro t
    rw [Tm.bind_bind, Tm.bind_bind]
    congr 1; funext x
    rcases x with p | i <;> simp [wk, lift, Tm.bind]
  funext x; refine snoc_cases ?_ ?_ ?_ x <;> simp [lift, Tm.bind]
  · intro p; exact h _
  · intro p; exact h _

lemma sub_sub (A : Fm P n) : ∀ {m l} (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m))
    (τ : Q ⊕ Fin m → Tm (R ⊕ Fin l)),
    (A.sub σ).sub τ = A.sub fun x => (σ x).bind τ := by
  induction A with
  | eq s t => intros; simp only [sub, Tm.bind_bind]
  | ne s t => intros; simp only [sub, Tm.bind_bind]
  | and A B ia ib => intros; simp only [sub, ia, ib]
  | or A B ia ib => intros; simp only [sub, ia, ib]
  | all A ih => intros; simp only [sub, ih, lift_bind]
  | ex A ih => intros; simp only [sub, ih, lift_bind]

lemma lift_var : lift (.var : P ⊕ Fin n → Tm (P ⊕ Fin n)) = .var := by
  funext x; refine snoc_cases ?_ ?_ ?_ x <;> simp [lift, Tm.bind, wk]

lemma sub_var (A : Fm P n) : A.sub .var = A := by
  induction A <;> simp_all [sub, Tm.bind_var, lift_var]

lemma neg_sub (A : Fm P n) : ∀ {m} (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)),
    (A.sub σ).neg = A.neg.sub σ := by
  induction A <;> intros <;> simp_all [sub, neg]

lemma neg_neg (A : Fm P n) : A.neg.neg = A := by
  induction A <;> simp_all [neg]

lemma rank_sub (A : Fm P n) : ∀ {m} (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)),
    (A.sub σ).rank = A.rank := by
  induction A <;> intros <;> simp_all [sub, rank]

lemma rank_neg (A : Fm P n) : A.neg.rank = A.rank := by
  induction A <;> simp_all [neg, rank]

lemma sub_congr (A : Fm P n) : ∀ {m} {σ τ : P ⊕ Fin n → Tm (Q ⊕ Fin m)},
    (∀ p, A.has p → σ (.inl p) = τ (.inl p)) → (∀ i, σ (.inr i) = τ (.inr i)) →
    A.sub σ = A.sub τ := by
  have tm : ∀ {n m} {σ τ : P ⊕ Fin n → Tm (Q ⊕ Fin m)} (t : Tm (P ⊕ Fin n)),
      (∀ p, t.has (.inl p) → σ (.inl p) = τ (.inl p)) → (∀ i, σ (.inr i) = τ (.inr i)) →
      t.bind σ = t.bind τ := fun t h1 h2 => t.bind_congr fun x hx => by
    rcases x with p | i
    · exact h1 p hx
    · exact h2 i
  have li : ∀ {n m} {σ τ : P ⊕ Fin n → Tm (Q ⊕ Fin m)}, (∀ i, σ (.inr i) = τ (.inr i)) →
      ∀ i, lift σ (.inr i) = lift τ (.inr i) := fun h i => by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [lift, h]
  induction A with
  | eq s t =>
    intro _ _ _ h1 h2
    simp only [sub]; rw [tm s (fun p h => h1 p (.inl h)) h2, tm t (fun p h => h1 p (.inr h)) h2]
  | ne s t =>
    intro _ _ _ h1 h2
    simp only [sub]; rw [tm s (fun p h => h1 p (.inl h)) h2, tm t (fun p h => h1 p (.inr h)) h2]
  | and A B ia ib =>
    intro _ _ _ h1 h2
    simp only [sub]; rw [ia (fun p h => h1 p (.inl h)) h2, ib (fun p h => h1 p (.inr h)) h2]
  | or A B ia ib =>
    intro _ _ _ h1 h2
    simp only [sub]; rw [ia (fun p h => h1 p (.inl h)) h2, ib (fun p h => h1 p (.inr h)) h2]
  | all A ih =>
    intro _ _ _ h1 h2
    simp only [sub]; rw [ih (fun p h => by simp [lift, h1 p h]) (li h2)]
  | ex A ih =>
    intro _ _ _ h1 h2
    simp only [sub]; rw [ih (fun p h => by simp [lift, h1 p h]) (li h2)]

/-- `A(t)`: insert `t` for the last variable. -/
def at_ (A : Fm P (n + 1)) (t : Tm (P ⊕ Fin n)) : Fm P n := A.sub (snoc .var t)

lemma lift_at (A : Fm P (n + 1)) (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)) (t : Tm (Q ⊕ Fin m)) :
    (A.sub (lift σ)).at_ t = A.sub (snoc σ t) := by
  rw [at_, sub_sub]
  congr 1; funext x
  have h : ∀ s : Tm (Q ⊕ Fin m), (s.bind wk).bind (snoc .var t) = s := by
    intro s
    rw [Tm.bind_bind]
    conv_rhs => rw [← s.bind_var]
    congr 1; funext x
    rcases x with p | i <;> simp [wk, Tm.bind]
  refine snoc_cases ?_ ?_ ?_ x <;> simp [lift, Tm.bind]
  · intro p; exact h _
  · intro p; exact h _

/-- Bind all free variables by `∀` in front. -/
def close : (n : ℕ) → Fm P n → Fm P 0
  | 0, A => A
  | n + 1, A => close n (.all A)

end Fm

/-! ### The axioms -/

/-- The variable `i`. -/
def x_ (i : Fin n) : Tm (P ⊕ Fin n) := .var (.inr i)

/-- The first `n` variables stay, and `u` is inserted for the last one. -/
def plug (ι : Fin n → Fin m) (u : Tm (P ⊕ Fin m)) : P ⊕ Fin (n + 1) → Tm (P ⊕ Fin m)
  | .inl p => .var (.inl p)
  | .inr i => Fin.lastCases (motive := fun _ => Tm (P ⊕ Fin m)) u (fun j => x_ (ι j)) i

def Fm.IsLit : Fm P n → Prop
  | .eq _ _ => True
  | .ne _ _ => True
  | _ => False

/-- The axioms of `PA` with their free variables. -/
inductive Ax : (n : ℕ) → Fm Empty n → Prop
  | refl : Ax 1 (.eq (x_ 0) (x_ 0))
  | subst {j : ℕ} (A : Fm Empty (j + 1)) : A.IsLit → Ax (j + 2)
      (.imp (.and (.eq (x_ (Fin.last j).castSucc) (x_ (Fin.last (j + 1))))
          (A.sub (plug (fun i => i.castSucc.castSucc) (x_ (Fin.last j).castSucc))))
        (A.sub (plug (fun i => i.castSucc.castSucc) (x_ (Fin.last (j + 1))))))
  | succ_ne : Ax 1 (.ne (x_ 0).succ .zero)
  | succ_inj : Ax 2 (.imp (.eq (x_ 0).succ (x_ 1).succ) (.eq (x_ 0) (x_ 1)))
  | proj {k} (i : Fin k) : Ax k (.eq (.app (.proj i) x_) (x_ i))
  | comp {k r} (f : Sym r) (u : Fin r → Sym k) :
      Ax k (.eq (.app (.comp f u) x_) (.app f fun j => .app (u j) x_))
  | prec_zero {k} (g : Sym k) (h : Sym (k + 2)) :
      Ax k (.eq (.app (.prec g h) (Fin.cons .zero x_)) (.app g x_))
  | prec_succ {k} (g : Sym k) (h : Sym (k + 2)) :
      Ax (k + 1) (.eq
        (.app (.prec g h) (Fin.cons (x_ (Fin.last k)).succ fun j => x_ j.castSucc))
        (.app h (Fin.cons
          (.app (.prec g h) (Fin.cons (x_ (Fin.last k)) fun j => x_ j.castSucc))
          (Fin.cons (x_ (Fin.last k)) fun j => x_ j.castSucc))))
  | ind {j : ℕ} (A : Fm Empty (j + 1)) : Ax j
      (.imp (.and (A.sub (plug id .zero))
          (.all (.imp A (A.sub (plug Fin.castSucc (x_ (Fin.last j)).succ)))))
        (.all A))

/-- The axioms of `PA`. -/
def IsAxiom (E : Fm Empty 0) : Prop := ∃ n B, Ax n B ∧ E = B.close

/-! ### The finite calculus with cuts, and provability -/

/-- A parameter. -/
def par (c : ℕ) : Tm (ℕ ⊕ Fin n) := .var (.inl c)

/-- The calculus of `logic.proof-theory.calculus`, with the cut. -/
inductive LK : Set (Fm ℕ 0) → Prop
  | ax {Γ s t} : Fm.eq s t ∈ Γ → Fm.ne s t ∈ Γ → LK Γ
  | and {Γ A B} : LK (insert A Γ) → LK (insert B Γ) → LK (insert (.and A B) Γ)
  | or {Γ A B} : LK (insert A (insert B Γ)) → LK (insert (.or A B) Γ)
  | all {Γ A} (c : ℕ) : (∀ B ∈ Γ, ¬ B.has c) → ¬ A.has c →
      LK (insert (A.at_ (par c)) Γ) → LK (insert (.all A) Γ)
  | ex {Γ A} (t : Tm (ℕ ⊕ Fin 0)) : LK (insert (A.at_ t) Γ) → LK (insert (.ex A) Γ)
  | cut {Γ} (C : Fm ℕ 0) : LK (insert C Γ) → LK (insert C.neg Γ) → LK Γ

/-- A formula of `PA` as one that may contain parameters. -/
def emb (A : Fm Empty n) : Fm ℕ n := A.sub (Sum.elim Empty.elim x_)

/-- `PA ⊢ A`: finitely many axioms and the rules of logic give `A`. -/
def PA (A : Fm Empty 0) : Prop :=
  ∃ L : Set (Fm Empty 0), L.Finite ∧ (∀ E ∈ L, IsAxiom E) ∧
    LK (insert (emb A) ((fun E => (emb E).neg) '' L))

/-! ### Closed formulas up to terms with the same value -/

/-- The value of a closed term. -/
def val (t : Tm (Empty ⊕ Fin 0)) : ℕ := t.ev fun _ => 0

/-- `A` and `B` arise from one formula by inserting closed terms with the same values. -/
def Same (A B : Fm Empty 0) : Prop :=
  ∃ (P : Type) (n : ℕ) (D : Fm P n) (σ τ : P ⊕ Fin n → Tm (Empty ⊕ Fin 0)),
    (∀ x, val (σ x) = val (τ x)) ∧ A = D.sub σ ∧ B = D.sub τ

/-- Closed formulas, where formulas that differ only in terms with the same value are equal. -/
def F : Type := Quot Same

/-- The outermost sign of a closed formula, and what stands below it. -/
inductive Shape : Type
  | lit (p : Prop)
  | and (A B : F)
  | or (A B : F)
  | all (A : ℕ → F)
  | ex (A : ℕ → F)

def cls (A : Fm Empty 0) : F := Quot.mk _ A

def shape : Fm Empty 0 → Shape
  | .eq s t => .lit (val s = val t)
  | .ne s t => .lit (val s ≠ val t)
  | .and A B => .and (cls A) (cls B)
  | .or A B => .or (cls A) (cls B)
  | .all A => .all fun n => cls (A.at_ (.num n))
  | .ex A => .ex fun n => cls (A.at_ (.num n))

lemma val_bind (t : Tm (P ⊕ Fin n)) {σ τ : P ⊕ Fin n → Tm (Empty ⊕ Fin 0)}
    (h : ∀ x, val (σ x) = val (τ x)) : val (t.bind σ) = val (t.bind τ) := by
  simp only [val, Tm.ev_bind]
  congr 1; funext x; exact h x

lemma same_at (D : Fm P (n + 1)) {σ τ : P ⊕ Fin n → Tm (Empty ⊕ Fin 0)}
    (h : ∀ x, val (σ x) = val (τ x)) {s t} (hs : val s = val t) :
    cls ((D.sub (lift σ)).at_ s) = cls ((D.sub (lift τ)).at_ t) := by
  rw [Fm.lift_at, Fm.lift_at]
  refine Quot.sound ⟨P, n + 1, D, _, _, fun x => ?_, rfl, rfl⟩
  refine snoc_cases ?_ ?_ ?_ x <;> simp [h, hs]

lemma shape_same {A B : Fm Empty 0} : Same A B → shape A = shape B := by
  rintro ⟨P, n, D, σ, τ, h, rfl, rfl⟩
  have hc : ∀ D : Fm P n, cls (D.sub σ) = cls (D.sub τ) :=
    fun D => Quot.sound ⟨P, n, D, σ, τ, h, rfl, rfl⟩
  cases D with
  | eq s t => simp only [Fm.sub, shape, val_bind _ h]
  | ne s t => simp only [Fm.sub, shape, val_bind _ h]
  | and A B => simp only [Fm.sub, shape, hc]
  | or A B => simp only [Fm.sub, shape, hc]
  | all A => simp only [Fm.sub, shape, same_at A h rfl]
  | ex A => simp only [Fm.sub, shape, same_at A h rfl]

namespace F

def view : F → Shape := Quot.lift shape fun _ _ => shape_same

def neg : F → F := Quot.map Fm.neg <| by
  rintro _ _ ⟨P, n, D, σ, τ, h, rfl, rfl⟩
  exact ⟨P, n, D.neg, σ, τ, h, D.neg_sub _, D.neg_sub _⟩

def rank : F → ℕ := Quot.lift Fm.rank <| by
  rintro _ _ ⟨P, n, D, σ, τ, _, rfl, rfl⟩
  rw [Fm.rank_sub, Fm.rank_sub]

lemma neg_neg (X : F) : X.neg.neg = X := by
  induction X using Quot.ind with | _ A => exact congrArg cls A.neg_neg
lemma rank_neg (X : F) : X.neg.rank = X.rank := by
  induction X using Quot.ind with | _ A => exact A.rank_neg

lemma view_neg_lit {X : F} {p : Prop} (h : X.view = .lit p) : X.neg.view = .lit ¬p := by
  induction X using Quot.ind with | _ A =>
  change shape A = _ at h; change shape A.neg = _
  cases A <;> simp only [shape, Shape.lit.injEq, reduceCtorEq] at h
  · subst h; rfl
  · subst h; simp [shape, Fm.neg]

lemma view_neg_and {X A B : F} (h : X.view = .and A B) : X.neg.view = .or A.neg B.neg := by
  induction X using Quot.ind with | _ D =>
  change shape D = _ at h; change shape D.neg = _
  cases D <;> simp only [shape, Shape.and.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

lemma view_neg_or {X A B : F} (h : X.view = .or A B) : X.neg.view = .and A.neg B.neg := by
  induction X using Quot.ind with | _ D =>
  change shape D = _ at h; change shape D.neg = _
  cases D <;> simp only [shape, Shape.or.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

lemma view_neg_all {X : F} {A : ℕ → F} (h : X.view = .all A) :
    X.neg.view = .ex fun n => (A n).neg := by
  induction X using Quot.ind with | _ D =>
  change shape D = _ at h; change shape D.neg = _
  cases D <;> simp only [shape, Shape.all.injEq, reduceCtorEq] at h
  subst h
  simp only [Fm.neg, shape, Fm.at_, ← Fm.neg_sub]; rfl

lemma view_neg_ex {X : F} {A : ℕ → F} (h : X.view = .ex A) :
    X.neg.view = .all fun n => (A n).neg := by
  induction X using Quot.ind with | _ D =>
  change shape D = _ at h; change shape D.neg = _
  cases D <;> simp only [shape, Shape.ex.injEq, reduceCtorEq] at h
  subst h
  simp only [Fm.neg, shape, Fm.at_, ← Fm.neg_sub]; rfl

lemma rank_and {X A B : F} (h : X.view = .and A B) : X.rank = A.rank + B.rank + 1 := by
  induction X using Quot.ind with | _ D =>
  change shape D = _ at h
  cases D <;> simp only [shape, Shape.and.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

lemma rank_or {X A B : F} (h : X.view = .or A B) : X.rank = A.rank + B.rank + 1 := by
  induction X using Quot.ind with | _ D =>
  change shape D = _ at h
  cases D <;> simp only [shape, Shape.or.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

lemma rank_all {X : F} {A : ℕ → F} (h : X.view = .all A) (n : ℕ) :
    X.rank = (A n).rank + 1 := by
  induction X using Quot.ind with | _ D =>
  change shape D = _ at h
  cases D <;> simp only [shape, Shape.all.injEq, reduceCtorEq] at h
  subst h
  exact congrArg (· + 1) (Fm.rank_sub _ _).symm

lemma rank_ex {X : F} {A : ℕ → F} (h : X.view = .ex A) (n : ℕ) :
    X.rank = (A n).rank + 1 := by
  induction X using Quot.ind with | _ D =>
  change shape D = _ at h
  cases D <;> simp only [shape, Shape.ex.injEq, reduceCtorEq] at h
  subst h
  exact congrArg (· + 1) (Fm.rank_sub _ _).symm

end F

/-! ### Inserting numerals -/

/-- The closed formula that arises if numerals are inserted. -/
def cl (e : P ⊕ Fin n → ℕ) (A : Fm P n) : F := cls (A.sub fun x => .num (e x))

lemma val_num (k : ℕ) : val (.num k) = k := Tm.ev_num _ _

lemma val_cl (e : P ⊕ Fin n → ℕ) (t : Tm (P ⊕ Fin n)) :
    val (t.bind fun x => .num (e x)) = t.ev e := by
  simp only [val, Tm.ev_bind, Tm.ev_num]

/-- Terms may be evaluated before they are inserted. -/
lemma cl_sub (e : Q ⊕ Fin m → ℕ) (σ : P ⊕ Fin n → Tm (Q ⊕ Fin m)) (A : Fm P n) :
    cl e (A.sub σ) = cl (fun x => (σ x).ev e) A := by
  rw [cl, Fm.sub_sub]
  refine Quot.sound ⟨P, n, A, _, _, fun x => ?_, rfl, rfl⟩
  rw [val_cl, val_num]

lemma cl_neg (e : P ⊕ Fin n → ℕ) (A : Fm P n) : cl e A.neg = (cl e A).neg :=
  congrArg cls (A.neg_sub _).symm

lemma cl_rank (e : P ⊕ Fin n → ℕ) (A : Fm P n) : (cl e A).rank = A.rank := A.rank_sub _

lemma cl_closed (e : Empty ⊕ Fin 0 → ℕ) (A : Fm Empty 0) : cl e A = cls A := by
  rw [cl]; congr 1
  conv_rhs => rw [← A.sub_var]
  congr 1; funext x; rcases x with p | i
  · exact p.elim
  · exact i.elim0

lemma cl_emb (e : ℕ ⊕ Fin 0 → ℕ) (A : Fm Empty 0) : cl e (emb A) = cls A := by
  rw [emb, cl_sub, cl_closed]

variable (e : P ⊕ Fin n → ℕ)

lemma view_eq (s t : Tm (P ⊕ Fin n)) : (cl e (.eq s t)).view = .lit (s.ev e = t.ev e) := by
  change Shape.lit _ = _; rw [val_cl, val_cl]
lemma view_ne (s t : Tm (P ⊕ Fin n)) : (cl e (.ne s t)).view = .lit (s.ev e ≠ t.ev e) := by
  change Shape.lit _ = _; rw [val_cl, val_cl]
lemma view_and (A B : Fm P n) : (cl e (.and A B)).view = .and (cl e A) (cl e B) := rfl
lemma view_or (A B : Fm P n) : (cl e (.or A B)).view = .or (cl e A) (cl e B) := rfl
lemma cl_at (A : Fm P (n + 1)) (k : ℕ) :
    cls ((A.sub (lift fun x => .num (e x))).at_ (.num k)) = cl (snoc e k) A := by
  rw [Fm.lift_at, cl, ← comp_snoc]
lemma view_all (A : Fm P (n + 1)) :
    (cl e (.all A)).view = .all fun k => cl (snoc e k) A := by
  change Shape.all _ = _; congr 1; funext k; exact cl_at e A k
lemma view_ex (A : Fm P (n + 1)) :
    (cl e (.ex A)).view = .ex fun k => cl (snoc e k) A := by
  change Shape.ex _ = _; congr 1; funext k; exact cl_at e A k

end Arche.Lessons.OrdinalsAndArithmetic.Shared

import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Common

/-!
# Dependent types

The system of `logic.lambda.dependent-types`, with the weakening of judgements. A code and its type
are written in the same way, as in the text, so types and terms are expressions of one kind.
Variables are numbers: `var 0` is the last variable of the context. The type `A` of the variable in
`λ x : A. b(x)` and the element `a` in `J(d, q)`, for `q : a = a'`, are regarded as parts of the
term.
-/

namespace Arche.Lessons.TypesAndTruth.DependentTypes

/-- Expressions. In `pi A B`, `sig A B`, `lam A b` and `J a d q` the second expression has one new
variable; in `recN c e n` the expression `e` has two, `u = var 0` and `n = var 1`. -/
inductive Tm : Type
  | var (i : ℕ)
  | pi (A B : Tm) | lam (A b : Tm) | app (f a : Tm)
  | sig (A B : Tm) | pair (a b : Tm) | fst (p : Tm) | snd (p : Tm)
  | eq (A a a' : Tm) | refl (a : Tm) | J (a d q : Tm)
  | nat | zero | succ (n : Tm) | recN (c e n : Tm)
  | bot | abort (C z : Tm)
  | U

namespace Tm

/-- A map of variables under a binder. -/
def up (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => r i + 1

/-- Rename the variables. -/
def ren (r : ℕ → ℕ) : Tm → Tm
  | var i => var (r i)
  | pi A B => pi (A.ren r) (B.ren (up r))
  | lam A b => lam (A.ren r) (b.ren (up r))
  | app f a => app (f.ren r) (a.ren r)
  | sig A B => sig (A.ren r) (B.ren (up r))
  | pair a b => pair (a.ren r) (b.ren r)
  | fst p => fst (p.ren r)
  | snd p => snd (p.ren r)
  | eq A a b => eq (A.ren r) (a.ren r) (b.ren r)
  | refl a => refl (a.ren r)
  | J a d q => J (a.ren r) (d.ren (up r)) (q.ren r)
  | nat => nat
  | zero => zero
  | succ n => succ (n.ren r)
  | recN c e n => recN (c.ren r) (e.ren (up (up r))) (n.ren r)
  | bot => bot
  | abort C z => abort (C.ren r) (z.ren r)
  | U => U

/-- The same expression in a context with one more variable. -/
abbrev wk (t : Tm) : Tm := t.ren Nat.succ

/-- The list `a, σ 0, σ 1, …` -/
def cons {X : Type*} (a : X) (σ : ℕ → X) : ℕ → X
  | 0 => a
  | i + 1 => σ i

/-- A substitution under a binder. -/
def lift (σ : ℕ → Tm) : ℕ → Tm := cons (var 0) fun i => (σ i).wk

/-- Substitute expressions for all variables. -/
def sub (σ : ℕ → Tm) : Tm → Tm
  | var i => σ i
  | pi A B => pi (A.sub σ) (B.sub (lift σ))
  | lam A b => lam (A.sub σ) (b.sub (lift σ))
  | app f a => app (f.sub σ) (a.sub σ)
  | sig A B => sig (A.sub σ) (B.sub (lift σ))
  | pair a b => pair (a.sub σ) (b.sub σ)
  | fst p => fst (p.sub σ)
  | snd p => snd (p.sub σ)
  | eq A a b => eq (A.sub σ) (a.sub σ) (b.sub σ)
  | refl a => refl (a.sub σ)
  | J a d q => J (a.sub σ) (d.sub (lift σ)) (q.sub σ)
  | nat => nat
  | zero => zero
  | succ n => succ (n.sub σ)
  | recN c e n => recN (c.sub σ) (e.sub (lift (lift σ))) (n.sub σ)
  | bot => bot
  | abort C z => abort (C.sub σ) (z.sub σ)
  | U => U

/-- `B(a)` -/
abbrev at1 (B a : Tm) : Tm := B.sub (cons a var)
/-- `C(a, a', q)`, where `x, y, q` are the last three variables of `C`. -/
abbrev at3 (C a a' q : Tm) : Tm := C.sub (cons q (cons a' (cons a var)))
/-- `C(x, x, refl_x)` in the context `x : A` -/
abbrev diag (C : Tm) : Tm :=
  C.sub (cons (refl (var 0)) (cons (var 0) (cons (var 0) fun i => var (i + 1))))
/-- `C(s n)` in the context `n : N, u : C(n)` -/
abbrev next (C : Tm) : Tm := C.sub (cons (succ (var 1)) fun i => var (i + 2))
/-- `A → B` -/
abbrev arr (A B : Tm) : Tm := pi A B.wk

end Tm
open Tm

/-- A context; the last variable comes first. -/
abbrev Ctx := List Tm

/-- `x_i : A` stands in the context. -/
inductive HasVar : Ctx → ℕ → Tm → Prop
  | zero {Γ A} : HasVar (A :: Γ) 0 A.wk
  | succ {Γ A B i} : HasVar Γ i A → HasVar (B :: Γ) (i + 1) A.wk

/-- The judgements: `Γ` is a context, `A` is a type, `a : A`, `A ≡ A'`, `a ≡ a' : A`. -/
inductive Judg : Type
  | ctx (Γ : Ctx)
  | ty (Γ : Ctx) (A : Tm)
  | tm (Γ : Ctx) (a A : Tm)
  | tyEq (Γ : Ctx) (A A' : Tm)
  | tmEq (Γ : Ctx) (a a' A : Tm)
open Judg

/-- The context `Γ, x : A, y : A, q : x = y` -/
abbrev eqCtx (Γ : Ctx) (A : Tm) : Ctx := eq A.wk.wk (var 1) (var 0) :: A.wk :: A :: Γ

/-- `logic.lambda.dependent-types`: the rules. The type `U` of small types belongs to the system
if `u` holds. -/
inductive Der (u : Prop) : Judg → Prop
  -- contexts and variables
  | nil : Der u (ctx [])
  | cons {Γ A} : Der u (ctx Γ) → Der u (ty Γ A) → Der u (ctx (A :: Γ))
  | var {Γ i A} : Der u (ctx Γ) → HasVar Γ i A → Der u (tm Γ (.var i) A)
  -- equality by computation is an equivalence relation, and types can be replaced by equal types
  | tyRefl {Γ A} : Der u (ty Γ A) → Der u (tyEq Γ A A)
  | tySymm {Γ A A'} : Der u (tyEq Γ A A') → Der u (tyEq Γ A' A)
  | tyTrans {Γ A B C} : Der u (tyEq Γ A B) → Der u (tyEq Γ B C) → Der u (tyEq Γ A C)
  | tmRefl {Γ a A} : Der u (tm Γ a A) → Der u (tmEq Γ a a A)
  | tmSymm {Γ a a' A} : Der u (tmEq Γ a a' A) → Der u (tmEq Γ a' a A)
  | tmTrans {Γ a b c A} : Der u (tmEq Γ a b A) → Der u (tmEq Γ b c A) → Der u (tmEq Γ a c A)
  | conv {Γ a A A'} : Der u (tm Γ a A) → Der u (tyEq Γ A A') → Der u (tm Γ a A')
  | convEq {Γ a a' A A'} : Der u (tmEq Γ a a' A) → Der u (tyEq Γ A A') → Der u (tmEq Γ a a' A')
  -- functions
  | pi {Γ A B} : Der u (ty Γ A) → Der u (ty (A :: Γ) B) → Der u (ty Γ (pi A B))
  | lam {Γ A B b} : Der u (ty Γ A) → Der u (tm (A :: Γ) b B) → Der u (tm Γ (lam A b) (pi A B))
  | app {Γ A B f a} : Der u (tm Γ f (pi A B)) → Der u (tm Γ a A) → Der u (tm Γ (app f a) (B.at1 a))
  | beta {Γ A B b a} : Der u (ty Γ A) → Der u (tm (A :: Γ) b B) → Der u (tm Γ a A) →
      Der u (tmEq Γ (app (lam A b) a) (b.at1 a) (B.at1 a))
  | piEq {Γ A A' B B'} : Der u (ty Γ A) → Der u (tyEq Γ A A') → Der u (tyEq (A :: Γ) B B') →
      Der u (tyEq Γ (pi A B) (pi A' B'))
  | lamEq {Γ A A' B b b'} : Der u (ty Γ A) → Der u (tyEq Γ A A') → Der u (tmEq (A :: Γ) b b' B) →
      Der u (tmEq Γ (lam A b) (lam A' b') (pi A B))
  | appEq {Γ A B f f' a a'} : Der u (tmEq Γ f f' (pi A B)) → Der u (tmEq Γ a a' A) →
      Der u (tmEq Γ (app f a) (app f' a') (B.at1 a))
  -- pairs
  | sig {Γ A B} : Der u (ty Γ A) → Der u (ty (A :: Γ) B) → Der u (ty Γ (sig A B))
  | pair {Γ A B a b} : Der u (ty Γ A) → Der u (ty (A :: Γ) B) → Der u (tm Γ a A) →
      Der u (tm Γ b (B.at1 a)) → Der u (tm Γ (pair a b) (sig A B))
  | fst {Γ A B p} : Der u (tm Γ p (sig A B)) → Der u (tm Γ (fst p) A)
  | snd {Γ A B p} : Der u (tm Γ p (sig A B)) → Der u (tm Γ (snd p) (B.at1 (fst p)))
  | fstPair {Γ A B a b} : Der u (ty Γ A) → Der u (ty (A :: Γ) B) → Der u (tm Γ a A) →
      Der u (tm Γ b (B.at1 a)) → Der u (tmEq Γ (fst (pair a b)) a A)
  | sndPair {Γ A B a b} : Der u (ty Γ A) → Der u (ty (A :: Γ) B) → Der u (tm Γ a A) →
      Der u (tm Γ b (B.at1 a)) → Der u (tmEq Γ (snd (pair a b)) b (B.at1 a))
  | sigEq {Γ A A' B B'} : Der u (ty Γ A) → Der u (tyEq Γ A A') → Der u (tyEq (A :: Γ) B B') →
      Der u (tyEq Γ (sig A B) (sig A' B'))
  | pairEq {Γ A B a a' b b'} : Der u (ty Γ A) → Der u (ty (A :: Γ) B) → Der u (tmEq Γ a a' A) →
      Der u (tmEq Γ b b' (B.at1 a)) → Der u (tmEq Γ (pair a b) (pair a' b') (sig A B))
  | fstEq {Γ A B p p'} : Der u (tmEq Γ p p' (sig A B)) → Der u (tmEq Γ (fst p) (fst p') A)
  | sndEq {Γ A B p p'} : Der u (tmEq Γ p p' (sig A B)) →
      Der u (tmEq Γ (snd p) (snd p') (B.at1 (fst p)))
  -- equations
  | eq {Γ A a a'} : Der u (ty Γ A) → Der u (tm Γ a A) → Der u (tm Γ a' A) →
      Der u (ty Γ (eq A a a'))
  | refl {Γ A a} : Der u (tm Γ a A) → Der u (tm Γ (refl a) (.eq A a a))
  | J {Γ A C a a' d q} : Der u (ty Γ A) → Der u (ty (eqCtx Γ A) C) → Der u (tm Γ a A) →
      Der u (tm Γ a' A) → Der u (tm (A :: Γ) d C.diag) → Der u (tm Γ q (.eq A a a')) →
      Der u (tm Γ (J a d q) (C.at3 a a' q))
  | JRefl {Γ A C a d} : Der u (ty Γ A) → Der u (ty (eqCtx Γ A) C) → Der u (tm Γ a A) →
      Der u (tm (A :: Γ) d C.diag) →
      Der u (tmEq Γ (.J a d (.refl a)) (d.at1 a) (C.at3 a a (.refl a)))
  | eqEq {Γ A A' a a' b b'} : Der u (tyEq Γ A A') → Der u (tmEq Γ a a' A) → Der u (tmEq Γ b b' A) →
      Der u (tyEq Γ (.eq A a b) (.eq A' a' b'))
  | reflEq {Γ A a a'} : Der u (tmEq Γ a a' A) → Der u (tmEq Γ (.refl a) (.refl a') (.eq A a a))
  | JEq {Γ A C a b a' d d' q q'} : Der u (ty Γ A) → Der u (ty (eqCtx Γ A) C) →
      Der u (tmEq Γ a b A) → Der u (tm Γ a' A) → Der u (tmEq (A :: Γ) d d' C.diag) →
      Der u (tmEq Γ q q' (.eq A a a')) → Der u (tmEq Γ (.J a d q) (.J b d' q') (C.at3 a a' q))
  -- numbers
  | nat {Γ} : Der u (ctx Γ) → Der u (ty Γ nat)
  | zero {Γ} : Der u (ctx Γ) → Der u (tm Γ zero .nat)
  | succ {Γ n} : Der u (tm Γ n .nat) → Der u (tm Γ (succ n) .nat)
  | recN {Γ C c e n} : Der u (ty (.nat :: Γ) C) → Der u (tm Γ c (C.at1 .zero)) →
      Der u (tm (C :: .nat :: Γ) e C.next) → Der u (tm Γ n .nat) →
      Der u (tm Γ (recN c e n) (C.at1 n))
  | recZero {Γ C c e} : Der u (ty (.nat :: Γ) C) → Der u (tm Γ c (C.at1 .zero)) →
      Der u (tm (C :: .nat :: Γ) e C.next) → Der u (tmEq Γ (.recN c e .zero) c (C.at1 .zero))
  | recSucc {Γ C c e n} : Der u (ty (.nat :: Γ) C) → Der u (tm Γ c (C.at1 .zero)) →
      Der u (tm (C :: .nat :: Γ) e C.next) → Der u (tm Γ n .nat) →
      Der u (tmEq Γ (.recN c e (.succ n)) (e.sub (Tm.cons (.recN c e n) (Tm.cons n .var)))
        (C.at1 (.succ n)))
  | succEq {Γ n n'} : Der u (tmEq Γ n n' .nat) → Der u (tmEq Γ (.succ n) (.succ n') .nat)
  | recEq {Γ C c c' e e' n n'} : Der u (ty (.nat :: Γ) C) → Der u (tmEq Γ c c' (C.at1 .zero)) →
      Der u (tmEq (C :: .nat :: Γ) e e' C.next) → Der u (tmEq Γ n n' .nat) →
      Der u (tmEq Γ (.recN c e n) (.recN c' e' n') (C.at1 n))
  -- the empty type
  | bot {Γ} : Der u (ctx Γ) → Der u (ty Γ bot)
  | abort {Γ C z} : Der u (ty Γ C) → Der u (tm Γ z .bot) → Der u (tm Γ (abort C z) C)
  | abortEq {Γ C C' z z'} : Der u (ty Γ C) → Der u (tyEq Γ C C') → Der u (tmEq Γ z z' .bot) →
      Der u (tmEq Γ (.abort C z) (.abort C' z') C)
  -- the type of small types
  | U {Γ} : u → Der u (ctx Γ) → Der u (ty Γ U)
  | code {Γ A} : u → Der u (tm Γ A .U) → Der u (ty Γ A)
  | codeEq {Γ A A'} : u → Der u (tmEq Γ A A' .U) → Der u (tyEq Γ A A')
  | botU {Γ} : u → Der u (ctx Γ) → Der u (tm Γ .bot .U)
  | natU {Γ} : u → Der u (ctx Γ) → Der u (tm Γ .nat .U)
  | piU {Γ A B} : u → Der u (tm Γ A .U) → Der u (tm (A :: Γ) B .U) → Der u (tm Γ (.pi A B) .U)
  | sigU {Γ A B} : u → Der u (tm Γ A .U) → Der u (tm (A :: Γ) B .U) → Der u (tm Γ (.sig A B) .U)
  | eqU {Γ A a a'} : u → Der u (tm Γ A .U) → Der u (tm Γ a A) → Der u (tm Γ a' A) →
      Der u (tm Γ (.eq A a a') .U)
  | piUEq {Γ A A' B B'} : u → Der u (tm Γ A .U) → Der u (tmEq Γ A A' .U) →
      Der u (tmEq (A :: Γ) B B' .U) → Der u (tmEq Γ (.pi A B) (.pi A' B') .U)
  | sigUEq {Γ A A' B B'} : u → Der u (tm Γ A .U) → Der u (tmEq Γ A A' .U) →
      Der u (tmEq (A :: Γ) B B' .U) → Der u (tmEq Γ (.sig A B) (.sig A' B') .U)
  | eqUEq {Γ A A' a a' b b'} : u → Der u (tmEq Γ A A' .U) → Der u (tmEq Γ a a' A) →
      Der u (tmEq Γ b b' A) → Der u (tmEq Γ (.eq A a b) (.eq A' a' b') .U)

/-! ### Renaming and substitution of expressions -/

namespace Tm

lemma ren_ren (t : Tm) : ∀ r s : ℕ → ℕ, (t.ren r).ren s = t.ren (s ∘ r) := by
  have h : ∀ r s : ℕ → ℕ, up s ∘ up r = up (s ∘ r) := fun r s => by
    funext i; cases i <;> rfl
  induction t <;> intro r s <;> simp_all [ren]

lemma ren_sub (t : Tm) : ∀ (r : ℕ → ℕ) (σ : ℕ → Tm), (t.ren r).sub σ = t.sub (σ ∘ r) := by
  have h : ∀ (r : ℕ → ℕ) (σ : ℕ → Tm), lift σ ∘ up r = lift (σ ∘ r) := fun r σ => by
    funext i; cases i <;> rfl
  induction t <;> intro r σ <;> simp_all [ren, sub]

lemma sub_ren (t : Tm) : ∀ (σ : ℕ → Tm) (r : ℕ → ℕ),
    (t.sub σ).ren r = t.sub fun i => (σ i).ren r := by
  have h : ∀ (σ : ℕ → Tm) (r : ℕ → ℕ),
      (fun i => (lift σ i).ren (up r)) = lift fun i => (σ i).ren r := fun σ r => by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [lift, cons, wk, ren_ren]; rfl
  induction t <;> intro σ r <;> simp_all [ren, sub]

lemma sub_var (t : Tm) : t.sub var = t := by
  have h : lift var = var := by funext i; cases i <;> rfl
  induction t <;> simp_all [sub]

/-- `B` does not depend on the new variable. -/
lemma wk_at1 (B a : Tm) : B.wk.at1 a = B := by
  rw [at1, wk, ren_sub]; exact sub_var B

lemma wk_ren (t : Tm) (r : ℕ → ℕ) : (t.ren r).wk = t.wk.ren (up r) := by
  rw [wk, wk, ren_ren, ren_ren]; rfl

lemma at1_ren (B a : Tm) (r : ℕ → ℕ) : (B.at1 a).ren r = (B.ren (up r)).at1 (a.ren r) := by
  rw [at1, at1, sub_ren, ren_sub]; congr 1; funext i; cases i <;> rfl

lemma at2_ren (B a b : Tm) (r : ℕ → ℕ) : (B.sub (cons a (cons b var))).ren r =
    (B.ren (up (up r))).sub (cons (a.ren r) (cons (b.ren r) var)) := by
  rw [sub_ren, ren_sub]; congr 1; funext i; rcases i with _ | _ | i <;> rfl

lemma at3_ren (C a b q : Tm) (r : ℕ → ℕ) : (C.at3 a b q).ren r =
    (C.ren (up (up (up r)))).at3 (a.ren r) (b.ren r) (q.ren r) := by
  rw [at3, at3, sub_ren, ren_sub]; congr 1; funext i; rcases i with _ | _ | _ | i <;> rfl

lemma diag_ren (C : Tm) (r : ℕ → ℕ) : C.diag.ren (up r) = (C.ren (up (up (up r)))).diag := by
  rw [diag, diag, sub_ren, ren_sub]; congr 1; funext i; rcases i with _ | _ | _ | i <;> rfl

lemma next_ren (C : Tm) (r : ℕ → ℕ) : C.next.ren (up (up r)) = (C.ren (up r)).next := by
  rw [next, next, sub_ren, ren_sub]; congr 1; funext i; rcases i with _ | i <;> rfl

end Tm

/-! ### More variables in the context -/

/-- `r` sends the variables of `Γ` to variables of `Δ` with the same types. -/
def Ren (r : ℕ → ℕ) (Γ Δ : Ctx) : Prop := ∀ i A, HasVar Γ i A → HasVar Δ (r i) (A.ren r)

lemma Ren.up {r Γ Δ} (h : Ren r Γ Δ) (A : Tm) : Ren (up r) (A :: Γ) (A.ren r :: Δ) := by
  intro i B hB
  cases hB with
  | zero => rw [← wk_ren]; exact .zero
  | succ hB => rw [← wk_ren]; exact .succ (h _ _ hB)

/-- The renamed judgement holds in each context with the same variables and more. -/
def Moves (u : Prop) : Judg → Prop
  | ctx _ => True
  | ty Γ A => ∀ r Δ, Ren r Γ Δ → Der u (ctx Δ) → Der u (ty Δ (A.ren r))
  | tm Γ a A => ∀ r Δ, Ren r Γ Δ → Der u (ctx Δ) → Der u (tm Δ (a.ren r) (A.ren r))
  | tyEq Γ A A' => ∀ r Δ, Ren r Γ Δ → Der u (ctx Δ) → Der u (tyEq Δ (A.ren r) (A'.ren r))
  | tmEq Γ a a' A => ∀ r Δ, Ren r Γ Δ → Der u (ctx Δ) →
      Der u (tmEq Δ (a.ren r) (a'.ren r) (A.ren r))

lemma eqCtx_ren (Γ : Ctx) (A : Tm) (r : ℕ → ℕ) {Δ : Ctx} (h : Ren r Γ Δ) :
    Ren (Tm.up (Tm.up (Tm.up r))) (eqCtx Γ A) (eqCtx Δ (A.ren r)) := by
  have := ((h.up A).up A.wk).up (.eq A.wk.wk (.var 1) (.var 0))
  simp only [Tm.ren, ← wk_ren] at this
  exact this

lemma der_eqCtx {u Γ A} (m : Moves u (ty Γ A)) {r Δ} (hr : Ren r Γ Δ)
    (hΔ : Der u (ctx Δ)) : Der u (ctx (eqCtx Δ (A.ren r))) := by
  have h1 := m r Δ hr hΔ
  have c1 := Der.cons hΔ h1
  have h2 : Der u (ty (A.ren r :: Δ) (A.ren r).wk) := by
    rw [wk, ren_ren]
    refine m _ _ (fun i B hB => ?_) c1
    rw [← ren_ren]; exact .succ (hr i B hB)
  have c2 := Der.cons c1 h2
  have h3 : Der u (ty ((A.ren r).wk :: A.ren r :: Δ) (A.ren r).wk.wk) := by
    have e : ∀ t : Tm, (t.ren r).wk.wk = t.ren (Nat.succ ∘ Nat.succ ∘ r) := fun t => by
      rw [wk, wk, ren_ren, ren_ren]; rfl
    rw [e]
    refine m _ _ (fun i B hB => ?_) c2
    rw [← e]; exact .succ (.succ (hr i B hB))
  exact .cons c2 (.eq h3 (.var c2 (.succ .zero)) (.var c2 .zero))

theorem moves {u j} (h : Der u j) : Moves u j := by
  induction h with
  | nil => trivial
  | cons => trivial
  | var _ h => exact fun r Δ hr c => .var c (hr _ _ h)
  | tyRefl _ h => exact fun r Δ hr c => .tyRefl (h r Δ hr c)
  | tySymm _ h => exact fun r Δ hr c => .tySymm (h r Δ hr c)
  | tyTrans _ _ h k => exact fun r Δ hr c => .tyTrans (h r Δ hr c) (k r Δ hr c)
  | tmRefl _ h => exact fun r Δ hr c => .tmRefl (h r Δ hr c)
  | tmSymm _ h => exact fun r Δ hr c => .tmSymm (h r Δ hr c)
  | tmTrans _ _ h k => exact fun r Δ hr c => .tmTrans (h r Δ hr c) (k r Δ hr c)
  | conv _ _ h k => exact fun r Δ hr c => .conv (h r Δ hr c) (k r Δ hr c)
  | convEq _ _ h k => exact fun r Δ hr c => .convEq (h r Δ hr c) (k r Δ hr c)
  | pi _ _ h k =>
    exact fun r Δ hr c => .pi (h r Δ hr c) (k _ _ (hr.up _) (.cons c (h r Δ hr c)))
  | lam _ _ h k =>
    exact fun r Δ hr c => .lam (h r Δ hr c) (k _ _ (hr.up _) (.cons c (h r Δ hr c)))
  | app _ _ h k => intro r Δ hr c; rw [at1_ren]; exact .app (h r Δ hr c) (k r Δ hr c)
  | beta _ _ _ h k l =>
    intro r Δ hr c; rw [at1_ren, at1_ren]
    exact .beta (h r Δ hr c) (k _ _ (hr.up _) (.cons c (h r Δ hr c))) (l r Δ hr c)
  | piEq _ _ _ h k l =>
    exact fun r Δ hr c =>
      .piEq (h r Δ hr c) (k r Δ hr c) (l _ _ (hr.up _) (.cons c (h r Δ hr c)))
  | lamEq _ _ _ h k l =>
    exact fun r Δ hr c =>
      .lamEq (h r Δ hr c) (k r Δ hr c) (l _ _ (hr.up _) (.cons c (h r Δ hr c)))
  | appEq _ _ h k => intro r Δ hr c; rw [at1_ren]; exact .appEq (h r Δ hr c) (k r Δ hr c)
  | sig _ _ h k =>
    exact fun r Δ hr c => .sig (h r Δ hr c) (k _ _ (hr.up _) (.cons c (h r Δ hr c)))
  | pair _ _ _ _ h k l m =>
    exact fun r Δ hr c =>
      .pair (h r Δ hr c) (k _ _ (hr.up _) (.cons c (h r Δ hr c))) (l r Δ hr c)
        (at1_ren _ _ r ▸ m r Δ hr c)
  | fst _ h => exact fun r Δ hr c => .fst (h r Δ hr c)
  | snd _ h => intro r Δ hr c; rw [at1_ren]; exact .snd (h r Δ hr c)
  | fstPair _ _ _ _ h k l m =>
    exact fun r Δ hr c =>
      .fstPair (h r Δ hr c) (k _ _ (hr.up _) (.cons c (h r Δ hr c))) (l r Δ hr c)
        (at1_ren _ _ r ▸ m r Δ hr c)
  | sndPair _ _ _ _ h k l m =>
    intro r Δ hr c
    have m := m r Δ hr c
    rw [at1_ren] at m ⊢
    exact .sndPair (h r Δ hr c) (k _ _ (hr.up _) (.cons c (h r Δ hr c))) (l r Δ hr c) m
  | sigEq _ _ _ h k l =>
    exact fun r Δ hr c =>
      .sigEq (h r Δ hr c) (k r Δ hr c) (l _ _ (hr.up _) (.cons c (h r Δ hr c)))
  | pairEq _ _ _ _ h k l m =>
    exact fun r Δ hr c =>
      .pairEq (h r Δ hr c) (k _ _ (hr.up _) (.cons c (h r Δ hr c))) (l r Δ hr c)
        (at1_ren _ _ r ▸ m r Δ hr c)
  | fstEq _ h => exact fun r Δ hr c => .fstEq (h r Δ hr c)
  | sndEq _ h => intro r Δ hr c; rw [at1_ren]; exact .sndEq (h r Δ hr c)
  | eq _ _ _ h k l => exact fun r Δ hr c => .eq (h r Δ hr c) (k r Δ hr c) (l r Δ hr c)
  | refl _ h => exact fun r Δ hr c => .refl (h r Δ hr c)
  | J _ _ _ _ _ _ h k l m n o =>
    intro r Δ hr c; rw [at3_ren]
    have hd := n _ _ (hr.up _) (.cons c (h r Δ hr c))
    rw [diag_ren] at hd
    exact .J (h r Δ hr c) (k _ _ (eqCtx_ren _ _ r hr) (der_eqCtx h hr c)) (l r Δ hr c)
      (m r Δ hr c) hd (o r Δ hr c)
  | JRefl _ _ _ _ h k l n =>
    intro r Δ hr c; rw [at3_ren, at1_ren]
    have hd := n _ _ (hr.up _) (.cons c (h r Δ hr c))
    rw [diag_ren] at hd
    exact .JRefl (h r Δ hr c) (k _ _ (eqCtx_ren _ _ r hr) (der_eqCtx h hr c)) (l r Δ hr c) hd
  | eqEq _ _ _ h k l => exact fun r Δ hr c => .eqEq (h r Δ hr c) (k r Δ hr c) (l r Δ hr c)
  | reflEq _ h => exact fun r Δ hr c => .reflEq (h r Δ hr c)
  | JEq _ _ _ _ _ _ h k l m n o =>
    intro r Δ hr c; rw [at3_ren]
    have hd := n _ _ (hr.up _) (.cons c (h r Δ hr c))
    rw [diag_ren] at hd
    exact .JEq (h r Δ hr c) (k _ _ (eqCtx_ren _ _ r hr) (der_eqCtx h hr c)) (l r Δ hr c)
      (m r Δ hr c) hd (o r Δ hr c)
  | nat => exact fun r Δ hr c => .nat c
  | zero => exact fun r Δ hr c => .zero c
  | succ _ h => exact fun r Δ hr c => .succ (h r Δ hr c)
  | recN _ _ _ _ h k l m =>
    intro r Δ hr c; rw [at1_ren]
    have c1 := Der.cons c (.nat c)
    have h1 := h _ _ (hr.up _) c1
    have h2 := k r Δ hr c
    have h3 := l _ _ ((hr.up _).up _) (.cons c1 h1)
    rw [at1_ren] at h2; rw [next_ren] at h3
    exact .recN h1 h2 h3 (m r Δ hr c)
  | recZero _ _ _ h k l =>
    intro r Δ hr c
    have c1 := Der.cons c (.nat c)
    have h1 := h _ _ (hr.up _) c1
    have h2 := k r Δ hr c
    have h3 := l _ _ ((hr.up _).up _) (.cons c1 h1)
    rw [at1_ren] at h2 ⊢; rw [next_ren] at h3
    exact .recZero h1 h2 h3
  | recSucc _ _ _ _ h k l m =>
    intro r Δ hr c; rw [at1_ren, at2_ren]
    have c1 := Der.cons c (.nat c)
    have h1 := h _ _ (hr.up _) c1
    have h2 := k r Δ hr c
    have h3 := l _ _ ((hr.up _).up _) (.cons c1 h1)
    rw [at1_ren] at h2; rw [next_ren] at h3
    exact .recSucc h1 h2 h3 (m r Δ hr c)
  | succEq _ h => exact fun r Δ hr c => .succEq (h r Δ hr c)
  | recEq _ _ _ _ h k l m =>
    intro r Δ hr c; rw [at1_ren]
    have c1 := Der.cons c (.nat c)
    have h1 := h _ _ (hr.up _) c1
    have h2 := k r Δ hr c
    have h3 := l _ _ ((hr.up _).up _) (.cons c1 h1)
    rw [at1_ren] at h2; rw [next_ren] at h3
    exact .recEq h1 h2 h3 (m r Δ hr c)
  | bot => exact fun r Δ hr c => .bot c
  | abort _ _ h k => exact fun r Δ hr c => .abort (h r Δ hr c) (k r Δ hr c)
  | abortEq _ _ _ h k l => exact fun r Δ hr c => .abortEq (h r Δ hr c) (k r Δ hr c) (l r Δ hr c)
  | U hu => exact fun r Δ hr c => .U hu c
  | code hu _ h => exact fun r Δ hr c => .code hu (h r Δ hr c)
  | codeEq hu _ h => exact fun r Δ hr c => .codeEq hu (h r Δ hr c)
  | botU hu => exact fun r Δ hr c => .botU hu c
  | natU hu => exact fun r Δ hr c => .natU hu c
  | piU hu _ _ h k =>
    exact fun r Δ hr c =>
      .piU hu (h r Δ hr c) (k _ _ (hr.up _) (.cons c (.code hu (h r Δ hr c))))
  | sigU hu _ _ h k =>
    exact fun r Δ hr c =>
      .sigU hu (h r Δ hr c) (k _ _ (hr.up _) (.cons c (.code hu (h r Δ hr c))))
  | eqU hu _ _ _ h k l => exact fun r Δ hr c => .eqU hu (h r Δ hr c) (k r Δ hr c) (l r Δ hr c)
  | piUEq hu _ _ _ h k l =>
    exact fun r Δ hr c =>
      .piUEq hu (h r Δ hr c) (k r Δ hr c) (l _ _ (hr.up _) (.cons c (.code hu (h r Δ hr c))))
  | sigUEq hu _ _ _ h k l =>
    exact fun r Δ hr c =>
      .sigUEq hu (h r Δ hr c) (k r Δ hr c) (l _ _ (hr.up _) (.cons c (.code hu (h r Δ hr c))))
  | eqUEq hu _ _ _ h k l => exact fun r Δ hr c => .eqUEq hu (h r Δ hr c) (k r Δ hr c) (l r Δ hr c)

lemma ren_succ (Γ : Ctx) (B : Tm) : Ren Nat.succ Γ (B :: Γ) := fun _ _ h => .succ h

/-- The context of a judgement is a context. -/
def OfCtx (u : Prop) : Judg → Prop
  | ctx Γ => Der u (ctx Γ)
  | ty Γ _ => Der u (ctx Γ)
  | tm Γ _ _ => Der u (ctx Γ)
  | tyEq Γ _ _ => Der u (ctx Γ)
  | tmEq Γ _ _ _ => Der u (ctx Γ)

theorem ofCtx {u j} (h : Der u j) : OfCtx u j := by
  induction h with
  | nil => exact .nil
  | cons h k => exact .cons h k
  | recN _ _ _ _ _ h | recZero _ _ _ _ h | recSucc _ _ _ _ _ h | recEq _ _ _ _ _ h => exact h
  | _ => assumption

lemma Der.wkTy {u Γ A B} (h : Der u (ty Γ A)) (hB : Der u (ty Γ B)) : Der u (ty (B :: Γ) A.wk) :=
  moves h _ _ (ren_succ Γ B) (.cons (ofCtx h) hB)

lemma Der.wkTm {u Γ a A B} (h : Der u (tm Γ a A)) (hB : Der u (ty Γ B)) :
    Der u (tm (B :: Γ) a.wk A.wk) :=
  moves h _ _ (ren_succ Γ B) (.cons (ofCtx h) hB)

lemma ctx_eq {u Γ A} (h : Der u (ty Γ A)) : Der u (ctx (eqCtx Γ A)) := by
  have hA := h.wkTy h
  have c := Der.cons (ofCtx hA) hA
  exact .cons c (.eq (hA.wkTy hA) (.var c (.succ .zero)) (.var c .zero))

end Arche.Lessons.TypesAndTruth.DependentTypes

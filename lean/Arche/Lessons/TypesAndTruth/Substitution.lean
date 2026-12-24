import Arche.Lessons.TypesAndTruth.DependentTypes

/-!
# Substitution in derivations

In the system of `logic.lambda.dependent-types` one may substitute terms of the right types for the
variables of a judgement, and terms that are equal by computation give equal results. This is used
for the examples, in which types such as `R(x, f x)` occur.
-/

namespace Arche.Lessons.TypesAndTruth.DependentTypes
open Judg

namespace Tm

lemma wk_sub (t : Tm) (σ : ℕ → Tm) : t.wk.sub (lift σ) = (t.sub σ).wk := by
  rw [wk, wk, ren_sub, sub_ren]; rfl

lemma sub_sub (t : Tm) : ∀ σ τ : ℕ → Tm, (t.sub σ).sub τ = t.sub fun i => (σ i).sub τ := by
  have h : ∀ σ τ : ℕ → Tm, (fun i => (lift σ i).sub (lift τ)) = lift fun i => (σ i).sub τ :=
    fun σ τ => by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact wk_sub _ _
  induction t <;> intro σ τ <;> simp_all [sub]

/-- A renaming is a substitution of variables. -/
lemma sub_ren_eq (t : Tm) (r : ℕ → ℕ) : t.sub (fun i => var (r i)) = t.ren r := by
  have := ren_sub t r var
  rw [sub_var] at this; exact this.symm

lemma wk2_sub (t a b : Tm) (σ : ℕ → Tm) : t.wk.wk.sub (cons a (cons b σ)) = t.sub σ := by
  rw [wk, wk, ren_sub, ren_sub]; rfl
lemma wk3_sub (t a b c : Tm) (σ : ℕ → Tm) :
    t.wk.wk.wk.sub (cons a (cons b (cons c σ))) = t.sub σ := by
  rw [wk, ren_sub]; exact wk2_sub t b c σ

lemma at1_sub (B a : Tm) (σ : ℕ → Tm) : (B.at1 a).sub σ = (B.sub (lift σ)).at1 (a.sub σ) := by
  rw [at1, at1, sub_sub, sub_sub]; congr 1; funext i
  rcases i with _ | i
  · rfl
  · exact (wk_at1 _ _).symm

lemma at2_sub (B a b : Tm) (σ : ℕ → Tm) : (B.sub (cons a (cons b var))).sub σ =
    (B.sub (lift (lift σ))).sub (cons (a.sub σ) (cons (b.sub σ) var)) := by
  rw [sub_sub, sub_sub]; congr 1; funext i
  rcases i with _ | _ | i
  · rfl
  · rfl
  · exact ((wk2_sub (σ i) _ _ var).trans (sub_var _)).symm

lemma at3_sub (C a b q : Tm) (σ : ℕ → Tm) : (C.at3 a b q).sub σ =
    (C.sub (lift (lift (lift σ)))).at3 (a.sub σ) (b.sub σ) (q.sub σ) := by
  rw [at3, at3, sub_sub, sub_sub]; congr 1; funext i
  rcases i with _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · exact ((wk3_sub (σ i) _ _ _ var).trans (sub_var _)).symm

lemma diag_sub (C : Tm) (σ : ℕ → Tm) :
    C.diag.sub (lift σ) = (C.sub (lift (lift (lift σ)))).diag := by
  rw [diag, diag, sub_sub, sub_sub]; congr 1; funext i
  rcases i with _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · exact ((wk3_sub (σ i) _ _ _ _).trans (sub_ren_eq _ _)).symm

lemma next_sub (C : Tm) (σ : ℕ → Tm) :
    C.next.sub (lift (lift σ)) = (C.sub (lift σ)).next := by
  rw [next, next, sub_sub, sub_sub]; congr 1; funext i
  rcases i with _ | i
  · rfl
  · change (σ i).wk.wk = (σ i).wk.sub _
    rw [wk, wk, ren_ren, ren_sub]; exact (sub_ren_eq _ _).symm

end Tm
open Tm

/-- `σ` gives for each variable of `Γ` a term of the right type in the context `Δ`. -/
def Sub (u : Prop) (σ : ℕ → Tm) (Γ Δ : Ctx) : Prop :=
  ∀ i A, HasVar Γ i A → Der u (tm Δ (σ i) (A.sub σ))

variable {u : Prop} {Γ Δ : Ctx} {A : Tm} {σ τ : ℕ → Tm}

lemma Sub.lift (h : Sub u σ Γ Δ) (hA : Der u (ty Δ (A.sub σ))) :
    Sub u (Tm.lift σ) (A :: Γ) (A.sub σ :: Δ) := by
  intro i B hB
  cases hB with
  | zero => rw [wk_sub]; exact .var (.cons (ofCtx hA) hA) .zero
  | succ hB => rw [wk_sub]; exact (h _ _ hB).wkTm hA

lemma eqCtx_sub (hA : Der u (ty Δ (A.sub σ))) (h : Sub u σ Γ Δ) :
    Sub u (Tm.lift (Tm.lift (Tm.lift σ))) (eqCtx Γ A) (eqCtx Δ (A.sub σ)) := by
  have c := ctx_eq hA
  cases c with
  | cons _ c =>
    have h2 := (h.lift hA).lift (A := A.wk) (by rw [wk_sub]; exact hA.wkTy hA)
    rw [wk_sub] at h2
    have e : (Tm.eq A.wk.wk (.var 1) (.var 0)).sub (Tm.lift (Tm.lift σ)) =
        .eq (A.sub σ).wk.wk (.var 1) (.var 0) := by
      rw [Tm.sub, wk_sub, wk_sub]; rfl
    have h3 := h2.lift (A := .eq A.wk.wk (.var 1) (.var 0)) (by rw [e]; exact c)
    rw [e] at h3; exact h3

/-- The judgement holds after each substitution. -/
def Subst (u : Prop) : Judg → Prop
  | ctx _ => True
  | ty Γ A => ∀ σ Δ, Sub u σ Γ Δ → Der u (ctx Δ) → Der u (ty Δ (A.sub σ))
  | tm Γ a A => ∀ σ Δ, Sub u σ Γ Δ → Der u (ctx Δ) → Der u (tm Δ (a.sub σ) (A.sub σ))
  | tyEq Γ A A' => ∀ σ Δ, Sub u σ Γ Δ → Der u (ctx Δ) → Der u (tyEq Δ (A.sub σ) (A'.sub σ))
  | tmEq Γ a a' A => ∀ σ Δ, Sub u σ Γ Δ → Der u (ctx Δ) →
      Der u (tmEq Δ (a.sub σ) (a'.sub σ) (A.sub σ))

theorem subst {u j} (h : Der u j) : Subst u j := by
  induction h with
  | nil => trivial
  | cons => trivial
  | var _ h => exact fun σ Δ hr c => hr _ _ h
  | tyRefl _ h => exact fun σ Δ hr c => .tyRefl (h σ Δ hr c)
  | tySymm _ h => exact fun σ Δ hr c => .tySymm (h σ Δ hr c)
  | tyTrans _ _ h k => exact fun σ Δ hr c => .tyTrans (h σ Δ hr c) (k σ Δ hr c)
  | tmRefl _ h => exact fun σ Δ hr c => .tmRefl (h σ Δ hr c)
  | tmSymm _ h => exact fun σ Δ hr c => .tmSymm (h σ Δ hr c)
  | tmTrans _ _ h k => exact fun σ Δ hr c => .tmTrans (h σ Δ hr c) (k σ Δ hr c)
  | conv _ _ h k => exact fun σ Δ hr c => .conv (h σ Δ hr c) (k σ Δ hr c)
  | convEq _ _ h k => exact fun σ Δ hr c => .convEq (h σ Δ hr c) (k σ Δ hr c)
  | pi _ _ h k =>
    exact fun σ Δ hr c => .pi (h σ Δ hr c) (k _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c)))
  | lam _ _ h k =>
    exact fun σ Δ hr c => .lam (h σ Δ hr c) (k _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c)))
  | app _ _ h k => intro σ Δ hr c; rw [at1_sub]; exact .app (h σ Δ hr c) (k σ Δ hr c)
  | beta _ _ _ h k l =>
    intro σ Δ hr c; rw [at1_sub, at1_sub]
    exact .beta (h σ Δ hr c) (k _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c))) (l σ Δ hr c)
  | piEq _ _ _ h k l =>
    exact fun σ Δ hr c =>
      .piEq (h σ Δ hr c) (k σ Δ hr c) (l _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c)))
  | lamEq _ _ _ h k l =>
    exact fun σ Δ hr c =>
      .lamEq (h σ Δ hr c) (k σ Δ hr c) (l _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c)))
  | appEq _ _ h k => intro σ Δ hr c; rw [at1_sub]; exact .appEq (h σ Δ hr c) (k σ Δ hr c)
  | sig _ _ h k =>
    exact fun σ Δ hr c => .sig (h σ Δ hr c) (k _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c)))
  | pair _ _ _ _ h k l m =>
    exact fun σ Δ hr c =>
      .pair (h σ Δ hr c) (k _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c))) (l σ Δ hr c)
        (at1_sub _ _ σ ▸ m σ Δ hr c)
  | fst _ h => exact fun σ Δ hr c => .fst (h σ Δ hr c)
  | snd _ h => intro σ Δ hr c; rw [at1_sub]; exact .snd (h σ Δ hr c)
  | fstPair _ _ _ _ h k l m =>
    exact fun σ Δ hr c =>
      .fstPair (h σ Δ hr c) (k _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c))) (l σ Δ hr c)
        (at1_sub _ _ σ ▸ m σ Δ hr c)
  | sndPair _ _ _ _ h k l m =>
    intro σ Δ hr c
    have m := m σ Δ hr c
    rw [at1_sub] at m ⊢
    exact .sndPair (h σ Δ hr c) (k _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c))) (l σ Δ hr c) m
  | sigEq _ _ _ h k l =>
    exact fun σ Δ hr c =>
      .sigEq (h σ Δ hr c) (k σ Δ hr c) (l _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c)))
  | pairEq _ _ _ _ h k l m =>
    exact fun σ Δ hr c =>
      .pairEq (h σ Δ hr c) (k _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c))) (l σ Δ hr c)
        (at1_sub _ _ σ ▸ m σ Δ hr c)
  | fstEq _ h => exact fun σ Δ hr c => .fstEq (h σ Δ hr c)
  | sndEq _ h => intro σ Δ hr c; rw [at1_sub]; exact .sndEq (h σ Δ hr c)
  | eq _ _ _ h k l => exact fun σ Δ hr c => .eq (h σ Δ hr c) (k σ Δ hr c) (l σ Δ hr c)
  | refl _ h => exact fun σ Δ hr c => .refl (h σ Δ hr c)
  | J _ _ _ _ _ _ h k l m n o =>
    intro σ Δ hr c; rw [at3_sub]
    have hd := n _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c))
    rw [diag_sub] at hd
    exact .J (h σ Δ hr c) (k _ _ (eqCtx_sub (h σ Δ hr c) hr) (ctx_eq (h σ Δ hr c))) (l σ Δ hr c)
      (m σ Δ hr c) hd (o σ Δ hr c)
  | JRefl _ _ _ _ h k l n =>
    intro σ Δ hr c; rw [at3_sub, at1_sub]
    have hd := n _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c))
    rw [diag_sub] at hd
    exact .JRefl (h σ Δ hr c) (k _ _ (eqCtx_sub (h σ Δ hr c) hr) (ctx_eq (h σ Δ hr c))) (l σ Δ hr c) hd
  | eqEq _ _ _ h k l => exact fun σ Δ hr c => .eqEq (h σ Δ hr c) (k σ Δ hr c) (l σ Δ hr c)
  | reflEq _ h => exact fun σ Δ hr c => .reflEq (h σ Δ hr c)
  | JEq _ _ _ _ _ _ h k l m n o =>
    intro σ Δ hr c; rw [at3_sub]
    have hd := n _ _ (hr.lift (h σ Δ hr c)) (.cons c (h σ Δ hr c))
    rw [diag_sub] at hd
    exact .JEq (h σ Δ hr c) (k _ _ (eqCtx_sub (h σ Δ hr c) hr) (ctx_eq (h σ Δ hr c))) (l σ Δ hr c)
      (m σ Δ hr c) hd (o σ Δ hr c)
  | nat => exact fun σ Δ hr c => .nat c
  | zero => exact fun σ Δ hr c => .zero c
  | succ _ h => exact fun σ Δ hr c => .succ (h σ Δ hr c)
  | recN _ _ _ _ h k l m =>
    intro σ Δ hr c; rw [at1_sub]
    have c1 := Der.cons c (.nat c)
    have h1 := h _ _ (hr.lift (A := .nat) (.nat c)) c1
    have h2 := k σ Δ hr c
    have h3 := l _ _ ((hr.lift (A := .nat) (.nat c)).lift h1) (.cons c1 h1)
    rw [at1_sub] at h2; rw [next_sub] at h3
    exact .recN h1 h2 h3 (m σ Δ hr c)
  | recZero _ _ _ h k l =>
    intro σ Δ hr c
    have c1 := Der.cons c (.nat c)
    have h1 := h _ _ (hr.lift (A := .nat) (.nat c)) c1
    have h2 := k σ Δ hr c
    have h3 := l _ _ ((hr.lift (A := .nat) (.nat c)).lift h1) (.cons c1 h1)
    rw [at1_sub] at h2 ⊢; rw [next_sub] at h3
    exact .recZero h1 h2 h3
  | recSucc _ _ _ _ h k l m =>
    intro σ Δ hr c; rw [at1_sub, at2_sub]
    have c1 := Der.cons c (.nat c)
    have h1 := h _ _ (hr.lift (A := .nat) (.nat c)) c1
    have h2 := k σ Δ hr c
    have h3 := l _ _ ((hr.lift (A := .nat) (.nat c)).lift h1) (.cons c1 h1)
    rw [at1_sub] at h2; rw [next_sub] at h3
    exact .recSucc h1 h2 h3 (m σ Δ hr c)
  | succEq _ h => exact fun σ Δ hr c => .succEq (h σ Δ hr c)
  | recEq _ _ _ _ h k l m =>
    intro σ Δ hr c; rw [at1_sub]
    have c1 := Der.cons c (.nat c)
    have h1 := h _ _ (hr.lift (A := .nat) (.nat c)) c1
    have h2 := k σ Δ hr c
    have h3 := l _ _ ((hr.lift (A := .nat) (.nat c)).lift h1) (.cons c1 h1)
    rw [at1_sub] at h2; rw [next_sub] at h3
    exact .recEq h1 h2 h3 (m σ Δ hr c)
  | bot => exact fun σ Δ hr c => .bot c
  | abort _ _ h k => exact fun σ Δ hr c => .abort (h σ Δ hr c) (k σ Δ hr c)
  | abortEq _ _ _ h k l => exact fun σ Δ hr c => .abortEq (h σ Δ hr c) (k σ Δ hr c) (l σ Δ hr c)
  | U hu => exact fun σ Δ hr c => .U hu c
  | code hu _ h => exact fun σ Δ hr c => .code hu (h σ Δ hr c)
  | codeEq hu _ h => exact fun σ Δ hr c => .codeEq hu (h σ Δ hr c)
  | botU hu => exact fun σ Δ hr c => .botU hu c
  | natU hu => exact fun σ Δ hr c => .natU hu c
  | piU hu _ _ h k =>
    exact fun σ Δ hr c =>
      .piU hu (h σ Δ hr c) (k _ _ (hr.lift (.code hu (h σ Δ hr c))) (.cons c (.code hu (h σ Δ hr c))))
  | sigU hu _ _ h k =>
    exact fun σ Δ hr c =>
      .sigU hu (h σ Δ hr c) (k _ _ (hr.lift (.code hu (h σ Δ hr c))) (.cons c (.code hu (h σ Δ hr c))))
  | eqU hu _ _ _ h k l => exact fun σ Δ hr c => .eqU hu (h σ Δ hr c) (k σ Δ hr c) (l σ Δ hr c)
  | piUEq hu _ _ _ h k l =>
    exact fun σ Δ hr c =>
      .piUEq hu (h σ Δ hr c) (k σ Δ hr c) (l _ _ (hr.lift (.code hu (h σ Δ hr c))) (.cons c (.code hu (h σ Δ hr c))))
  | sigUEq hu _ _ _ h k l =>
    exact fun σ Δ hr c =>
      .sigUEq hu (h σ Δ hr c) (k σ Δ hr c) (l _ _ (hr.lift (.code hu (h σ Δ hr c))) (.cons c (.code hu (h σ Δ hr c))))
  | eqUEq hu _ _ _ h k l => exact fun σ Δ hr c => .eqUEq hu (h σ Δ hr c) (k σ Δ hr c) (l σ Δ hr c)

/-! ### Equal substitutions -/

/-- `σ` and `τ` give for each variable of `Γ` terms that are equal by computation. -/
structure Two (u : Prop) (σ τ : ℕ → Tm) (Γ Δ : Ctx) : Prop where
  l : Sub u σ Γ Δ
  e : ∀ i A, HasVar Γ i A → Der u (tmEq Δ (σ i) (τ i) (A.sub σ))
  c : Der u (ctx Δ)

lemma Two.lift (h : Two u σ τ Γ Δ) (hA : Der u (ty Δ (A.sub σ))) :
    Two u (Tm.lift σ) (Tm.lift τ) (A :: Γ) (A.sub σ :: Δ) := by
  have c := Der.cons h.c hA
  refine ⟨h.l.lift hA, fun i B hB => ?_, c⟩
  cases hB with
  | zero => rw [wk_sub]; exact .tmRefl (.var c .zero)
  | succ hB => rw [wk_sub]; exact moves (h.e _ _ hB) _ _ (ren_succ Δ _) c

/-- Types and terms are equal by computation after equal substitutions. -/
def Same (u : Prop) : Judg → Prop
  | ty Γ A => ∀ σ τ Δ, Two u σ τ Γ Δ → Der u (tyEq Δ (A.sub σ) (A.sub τ))
  | tm Γ a A => ∀ σ τ Δ, Two u σ τ Γ Δ → Der u (tmEq Δ (a.sub σ) (a.sub τ) (A.sub σ))
  | _ => True

theorem same {j} (h : Der u j) : Same u j := by
  induction h with
  | var _ h => exact fun σ τ Δ t => t.e _ _ h
  | conv _ h k => exact fun σ τ Δ t => .convEq (k σ τ Δ t) (subst h σ Δ t.l t.c)
  | pi hA _ h k =>
    intro σ τ Δ t
    have a := subst hA σ Δ t.l t.c
    exact .piEq a (h σ τ Δ t) (k _ _ _ (t.lift a))
  | lam hA _ h k =>
    intro σ τ Δ t
    have a := subst hA σ Δ t.l t.c
    exact .lamEq a (h σ τ Δ t) (k _ _ _ (t.lift a))
  | app _ _ h k => intro σ τ Δ t; rw [at1_sub]; exact .appEq (h σ τ Δ t) (k σ τ Δ t)
  | sig hA _ h k =>
    intro σ τ Δ t
    have a := subst hA σ Δ t.l t.c
    exact .sigEq a (h σ τ Δ t) (k _ _ _ (t.lift a))
  | pair hA hB _ _ _ _ k l =>
    intro σ τ Δ t
    have a := subst hA σ Δ t.l t.c
    have l := l σ τ Δ t
    rw [at1_sub] at l
    exact .pairEq a (subst hB _ _ (t.l.lift a) (.cons t.c a)) (k σ τ Δ t) l
  | fst _ h => exact fun σ τ Δ t => .fstEq (h σ τ Δ t)
  | snd _ h => intro σ τ Δ t; rw [at1_sub]; exact .sndEq (h σ τ Δ t)
  | eq _ _ _ h k l => exact fun σ τ Δ t => .eqEq (h σ τ Δ t) (k σ τ Δ t) (l σ τ Δ t)
  | refl _ h => exact fun σ τ Δ t => .reflEq (h σ τ Δ t)
  | J hA hC _ ha' _ _ _ _ k _ l m =>
    intro σ τ Δ t
    have a := subst hA σ Δ t.l t.c
    have l := l _ _ _ (t.lift a)
    rw [diag_sub] at l; rw [at3_sub]
    exact .JEq a (subst hC _ _ (eqCtx_sub a t.l) (ctx_eq a)) (k σ τ Δ t) (subst ha' σ Δ t.l t.c) l
      (m σ τ Δ t)
  | nat => exact fun σ τ Δ t => .tyRefl (.nat t.c)
  | zero => exact fun σ τ Δ t => .tmRefl (.zero t.c)
  | succ _ h => exact fun σ τ Δ t => .succEq (h σ τ Δ t)
  | recN hC _ _ _ _ k l m =>
    intro σ τ Δ t
    have n := Der.nat t.c
    have t1 := t.lift (A := .nat) n
    have h1 := subst hC _ _ t1.l t1.c
    have k := k σ τ Δ t
    have l := l _ _ _ (t1.lift h1)
    rw [at1_sub] at k ⊢; rw [next_sub] at l
    exact .recEq h1 k l (m σ τ Δ t)
  | bot => exact fun σ τ Δ t => .tyRefl (.bot t.c)
  | abort hC _ h k =>
    exact fun σ τ Δ t =>
      .abortEq (subst hC σ Δ t.l t.c) (h σ τ Δ t) (k σ τ Δ t)
  | U hu => exact fun σ τ Δ t => .tyRefl (.U hu t.c)
  | code hu _ h => exact fun σ τ Δ t => .codeEq hu (h σ τ Δ t)
  | botU hu => exact fun σ τ Δ t => .tmRefl (.botU hu t.c)
  | natU hu => exact fun σ τ Δ t => .tmRefl (.natU hu t.c)
  | piU hu hA _ h k =>
    intro σ τ Δ t
    have a := subst hA σ Δ t.l t.c
    exact .piUEq hu a (h σ τ Δ t) (k _ _ _ (t.lift (.code hu a)))
  | sigU hu hA _ h k =>
    intro σ τ Δ t
    have a := subst hA σ Δ t.l t.c
    exact .sigUEq hu a (h σ τ Δ t) (k _ _ _ (t.lift (.code hu a)))
  | eqU hu _ _ _ h k l => exact fun σ τ Δ t => .eqUEq hu (h σ τ Δ t) (k σ τ Δ t) (l σ τ Δ t)
  | _ => trivial

end Arche.Lessons.TypesAndTruth.DependentTypes

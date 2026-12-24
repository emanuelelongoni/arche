import Mathlib
import Arche.Lessons.Lambda.Terms

namespace Arche.Lessons.Lambda.SimpleTypes
open Terms Terms.T

inductive Ty where
  | base (i : ℕ)
  | arr (A B : Ty)

inductive Has : List Ty → T → Ty → Prop
  | var {Γ : List Ty} {i A} : Γ[i]? = some A → Has Γ (v i) A
  | app {Γ p q A B} : Has Γ p (.arr A B) → Has Γ q A → Has Γ (ap p q) B
  | abs {Γ p A B} : Has (A :: Γ) p B → Has Γ (lam p) (.arr A B)

variable {Γ Δ : List Ty} {p q : T} {A B : Ty}

theorem weaken (h : Has Γ p A) (r : ℕ → ℕ)
    (ok : ∀ i X, Γ[i]? = some X → Δ[r i]? = some X) : Has Δ (ren r p) A := by
  induction h generalizing Δ r with
  | var g => exact .var (ok _ _ g)
  | app _ _ i j => exact .app (i r ok) (j r ok)
  | abs _ i =>
    apply Has.abs
    apply i (up r)
    intro k X e
    cases k with
    | zero => exact e
    | succ k => exact ok k X e

theorem simultaneous (h : Has Γ p A) (s : ℕ → T)
    (ok : ∀ i X, Γ[i]? = some X → Has Δ (s i) X) : Has Δ (sub s p) A := by
  induction p generalizing Γ Δ A s with
  | v => cases h with | var e => exact ok _ _ e
  | ap _ _ i j => cases h with | app g k => exact .app (i g s ok) (j k s ok)
  | lam _ i =>
    cases h with
    | abs g =>
      apply Has.abs
      apply i g (liftS s)
      intro k X e
      cases k with
      | zero => exact .var e
      | succ k => exact weaken (ok k X e) Nat.succ (fun _ _ l => l)

theorem substitute (h : Has (A :: Γ) p B) (g : Has Γ q A) : Has Γ (inst p q) B := by
  apply simultaneous h
  intro i X e
  cases i with
  | zero => simp at e; subst X; exact g
  | succ => exact .var e

/-- logic.lambda.simple-types.proof, inversion at a redex and substitution. -/
theorem preservation (h : Has Γ p A) (g : Step p q) : Has Γ q A := by
  induction p generalizing Γ A q with
  | v => cases g
  | lam _ i =>
    cases h with | abs k => cases g with | abs l => exact .abs (i k l)
  | ap _ _ i j =>
    cases h with
    | app k l =>
      cases g with
      | left e => exact .app (i k e) l
      | right e => exact .app k (j l e)
      | beta => cases k with | abs e => exact substitute e l
end Arche.Lessons.Lambda.SimpleTypes

import Mathlib
import Arche.Lessons.Lambda.Terms
import Arche.Lessons.Lambda.SimpleTypes

namespace Arche.Lessons.Lambda.FalseNormal
open Terms Terms.T SimpleTypes

def omega := lam (ap (v 0) (v 0))
def loop := ap omega omega
def discard := ap (lam (lam (v 0))) loop

theorem omegaNormal : Normal omega := by
  apply lamN
  intro b g
  cases g with
  | left k | right k => cases k

theorem only {b} (h : Step loop b) : b = loop := by
  unfold loop omega at h
  cases h with
  | beta => rfl
  | left g | right g => exact (omegaNormal g).elim

theorem noNormal : ¬ ∃ b, Red loop b ∧ Normal b := by
  rintro ⟨b,h,n⟩
  have e : b = loop := by
    clear n
    induction h with
    | refl => rfl
    | tail _ g i => rw [i] at g; exact only g
  rw [e] at n
  exact n (.beta _ _ : Step loop loop)

theorem untyped (Γ : List Ty) (A : Ty) : ¬ Has Γ omega A := by
  intro h
  cases h with
  | abs g =>
    cases g with
    | app k l =>
      cases k with
      | var e =>
        cases l with
        | var d =>
          have eq := Option.some.inj (e.symm.trans d)
          have sz := congrArg sizeOf eq
          simp at sz; omega

/-- logic.lambda.false-normal.witness, the closed loop and the two orders. -/
theorem witness :
    Closed loop ∧ (¬ ∃ b, Red loop b ∧ Normal b) ∧
    Step discard (lam (v 0)) ∧ Normal (lam (v 0)) ∧
    (∃ f : ℕ → T, f 0 = discard ∧ ∀ i, Step (f i) (f (i+1))) ∧
    (∀ Γ A, ¬ Has Γ omega A) :=
  ⟨fun _ => rfl, noNormal, .beta _ _, lamN (varN _),
    ⟨fun _ => discard,rfl,fun _ => .right (.beta _ _)⟩, untyped⟩
end Arche.Lessons.Lambda.FalseNormal

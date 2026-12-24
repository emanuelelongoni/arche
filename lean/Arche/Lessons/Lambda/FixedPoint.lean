import Mathlib
import Arche.Lessons.Lambda.Terms

namespace Arche.Lessons.Lambda.FixedPoint
open Terms Terms.T

def W (f : T) := lam (ap (ren Nat.succ f) (ap (v 0) (v 0)))
def Y := lam (ap (W (v 0)) (W (v 0)))

/-- logic.lambda.fixed-point.proof (a), joining at F(WW). -/
theorem fixed (f : T) : EqB (ap Y f) (ap f (ap Y f)) := by
  have a : EqB (ap Y f) (ap (W f) (W f)) := beta _ _
  have b : EqB (ap (W f) (W f)) (ap f (ap (W f) (W f))) := by
    have e := beta (ap (ren Nat.succ f) (ap (v 0) (v 0))) (W f)
    simp only [inst,sub,cons, sr] at e
    simp only [show cons (W f) v ∘ Nat.succ = v from rfl, sid] at e
    exact e
  have c := appB (.refl f) a
  exact .trans _ _ _ a (.trans _ _ _ b (.symm _ _ c))

theorem closedApp {a b : T} (h : Closed a) (g : Closed b) : Closed (ap a b) := by
  intro s; simp [sub,h s,g s]

/-- logic.lambda.fixed-point.proof (b), self-application to the code of W. -/
theorem coded (code : T → T) (hc : ∀ m, Closed m → Closed (code m) ∧ Normal (code m))
    (A C : T) (ha : Closed A) (hc' : Closed C)
    (pair : ∀ m n, Closed m → Closed n → EqB (ap (ap A (code m)) (code n)) (code (ap m n)))
    (quoteCode : ∀ m, Closed m → EqB (ap C (code m)) (code (code m)))
    (f : T) (hf : Closed f) : ∃ x, Closed x ∧ EqB (ap f (code x)) x := by
  let p := ap f (ap (ap A (v 0)) (ap C (v 0)))
  let w := lam p
  have hw : Closed w := by
    intro s
    simp only [w,p,sub,hf _,ha _,hc' _]; rfl
  have hq := (hc w hw).1
  refine ⟨ap w (code w), closedApp hw hq, .symm _ _ ?_⟩
  have e := beta p (code w)
  simp only [inst,p,sub,hf _,ha _,hc' _,cons] at e
  exact .trans _ _ _ e (appB (.refl f) (.trans _ _ _
    (appB (.refl _) (quoteCode w hw)) (pair w (code w) hw hq)))

/-- logic.lambda.fixed-point.proof, both fixed-point constructions. -/
theorem fixedPoints :
    (∀ f, EqB (ap Y f) (ap f (ap Y f))) ∧
    (∀ code : T → T, (∀ m, Closed m → Closed (code m) ∧ Normal (code m)) →
      ∀ A C, Closed A → Closed C →
      (∀ m n, Closed m → Closed n → EqB (ap (ap A (code m)) (code n)) (code (ap m n))) →
      (∀ m, Closed m → EqB (ap C (code m)) (code (code m))) →
      ∀ f, Closed f → ∃ x, Closed x ∧ EqB (ap f (code x)) x) :=
  ⟨fixed,coded⟩
end Arche.Lessons.Lambda.FixedPoint

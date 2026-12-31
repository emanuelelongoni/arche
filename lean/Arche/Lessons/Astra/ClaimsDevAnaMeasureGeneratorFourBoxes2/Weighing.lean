import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes2.Weighing

theorem oneMore (a b c d : ℝ) :
    a+b+c+d = 10 ∧ a+b = 6 ∧ b+c = 5 ∧ b = 2 ↔
    a = 4 ∧ b = 2 ∧ c = 3 ∧ d = 1 := by
  constructor
  · rintro ⟨h,i,j,k⟩
    exact ⟨by linarith,k,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num

def decides {α : Type} (w : ℝ → ℝ → ℝ → ℝ → α) :=
  ∀ a b c d x y z t : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ t →
    a+b+c+d = x+y+z+t → w a b c d = w x y z t → a=x ∧ b=y ∧ c=z ∧ d=t

theorem which :
    decides (fun a b c _ => (a,a+b,a+b+c)) ∧
    decides (fun a b c d => (a+b,a+c,a+d)) ∧
    ¬ decides (fun a b c d => (a+b,c+d)) ∧
    decides (fun a b c _ => (a,a+b,a+c)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b c d x y z t _ _ _ _ _ _ _ _ h e
    simp only [Prod.mk.injEq] at e
    obtain ⟨p,q,r⟩ := e
    exact ⟨p,by linarith,by linarith,by linarith⟩
  · intro a b c d x y z t _ _ _ _ _ _ _ _ h e
    simp only [Prod.mk.injEq] at e
    obtain ⟨p,q,r⟩ := e
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro h
    specialize h 2 1 1 1 1 2 1 1
    norm_num at h
  · intro a b c d x y z t _ _ _ _ _ _ _ _ h e
    simp only [Prod.mk.injEq] at e
    obtain ⟨p,q,r⟩ := e
    exact ⟨p,by linarith,by linarith,by linarith⟩

end Arche.Lessons.Astra.ClaimsDevAnaMeasureGeneratorFourBoxes2.Weighing

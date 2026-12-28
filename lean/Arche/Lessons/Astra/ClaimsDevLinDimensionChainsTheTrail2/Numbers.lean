import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Numbers

def reached (s d : ℤ) := ∃ x y : ℤ, x + y = s ∧ x - y = d

theorem same_parity :
    (∀ s d, reached s d ↔ s % 2 = d % 2) ∧
    reached 3 1 ∧ ¬ reached 4 1 ∧ reached 0 0 ∧ reached (-2) 6 ∧ ¬ reached 5 2 := by
  have h (s d : ℤ) : reached s d ↔ s % 2 = d % 2 := by
    constructor
    · rintro ⟨x,y,hx,hy⟩
      omega
    · intro e
      exact ⟨(s+d)/2,(s-d)/2,by omega,by omega⟩
  exact ⟨h, ⟨2,1,rfl,rfl⟩, fun e => by have := (h _ _).mp e; omega,
    ⟨0,0,rfl,rfl⟩, ⟨2,-4,rfl,rfl⟩, fun e => by have := (h _ _).mp e; omega⟩

def twice (x : ZMod 12) := 2*x

def imageAt (n : ℕ) : Finset (ZMod 12) := Finset.univ.image (twice^[n])

theorem doubling_twelve :
    imageAt 1 = {0,2,4,6,8,10} ∧ imageAt 2 = {0,4,8} ∧ imageAt 3 = imageAt 2 ∧
    (imageAt 1).card = 6 ∧ (imageAt 2).card = 3 ∧ (imageAt 3).card = 3 ∧
    twice 0 = twice 6 ∧ (0 : ZMod 12) ≠ 6 ∧ ¬ Function.Surjective twice := by
  unfold Function.Surjective
  decide

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail2.Numbers

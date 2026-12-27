import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard2.Values
open QuadraticAlgebra

abbrev G := QuadraticAlgebra ℤ (-1) 0

/-- All representatives in the prescribed range, using divisibility of the difference. -/
def representsI (z : G) (c : ℤ) : Prop :=
  0 ≤ c ∧ c < norm z ∧ z ∣ (⟨0,1⟩ : G) - (c : G)

theorem the_number_i :
    (∀ c : ℤ, representsI ⟨1,2⟩ c ↔ c = 2) ∧
    (∀ c : ℤ, representsI ⟨4,1⟩ c ↔ c = 13) ∧
    (∀ c : ℤ, representsI ⟨5,2⟩ c ↔ c = 12) ∧
    ((2*3 : ℤ) % 5 = 1 ∧ (2*15 : ℤ) % 29 = 1 ∧
      (2^2+1 : ℤ) = 5 ∧ (13^2+1 : ℤ) = 10*17 ∧ (12^2+1 : ℤ) = 5*29) := by
  refine ⟨?_,?_,?_,by decide⟩
  all_goals
    intro c
    constructor
    · rintro ⟨h,k,⟨x,y⟩,he⟩
      have hr := congrArg (fun w : G => w.re) he
      have hi := congrArg (fun w : G => w.im) he
      norm_num [norm_def] at hr hi k
      omega
    rintro rfl
    refine ⟨by decide, by norm_num [norm_def], ?_⟩
  · exact ⟨⟨0,1⟩, by ext <;> norm_num⟩
  · exact ⟨⟨-3,1⟩, by ext <;> norm_num⟩
  · exact ⟨⟨-2,1⟩, by ext <;> norm_num⟩

end Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard2.Values

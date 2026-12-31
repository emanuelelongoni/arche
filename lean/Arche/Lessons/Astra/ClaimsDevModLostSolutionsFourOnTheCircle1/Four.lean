import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Four
open MeasureTheory Set Real Filter Topology
noncomputable section

def inclusion : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := by simp
  map_add' := by decide

theorem certificate :
    (∀ x : ZMod 4, 6 • x = 0 ↔ x = 0 ∨ x = 2) ∧
    (∀ x : ZMod 4, 2 • x = 0 ↔ x = 0 ∨ x = 2) ∧
    Function.Injective inclusion ∧ inclusion 1 = 2 ∧
    ¬ ∃ v : ZMod 4 →+ ZMod 2, v 2 = 1 := by
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · change ∀ ⦃x y : ZMod 2⦄, inclusion x = inclusion y → x = y
    decide
  · rintro ⟨v,h⟩
    have zero : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [show (2 : ZMod 4) = 1 + 1 by decide,map_add,zero] at h
    exact zero_ne_one h

end
end Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Four

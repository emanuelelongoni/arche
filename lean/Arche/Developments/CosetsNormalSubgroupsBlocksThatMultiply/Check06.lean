import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Defs

namespace Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check06

def a (q : ℚ) := 3*q + 1
def tr (b q : ℚ) := q + b

theorem certificate :
    (a ∘ tr 2 = fun q => 3*q + 7) ∧ (tr 2 ∘ a = fun q => 3*q + 3) ∧
    ∀ b, (a ∘ tr 2 = tr b ∘ a ↔ b = 6) ∧ (tr 2 ∘ a = a ∘ tr b ↔ b = 2/3) := by
  refine ⟨?_, ?_, fun b => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  all_goals first
    | (intro h; have e := congrFun h 0; simp [a, tr] at e; linarith)
    | (try rintro rfl)
      funext q
      simp only [Function.comp_apply, a, tr]
      ring

#print axioms certificate
end Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check06

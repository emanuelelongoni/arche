import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables1.Divisions

abbrev G := GaussianInt

theorem divisions :
    Nat.Prime 1009 ∧ (11 : ZMod 1009)^504 = -1 ∧ (11 : ZMod 1009)^252 = 469 ∧
    (1009 : G) = 2 * ⟨469,1⟩ + ⟨71,-2⟩ ∧
    (⟨71,-2⟩ : G).norm < (⟨469,1⟩ : G).norm ∧
    (⟨469,1⟩ : G) = 7 * ⟨71,-2⟩ + ⟨-28,15⟩ ∧
    (⟨-28,15⟩ : G).norm < (⟨71,-2⟩ : G).norm ∧
    (⟨71,-2⟩ : G) = ⟨-2,-1⟩ * ⟨-28,15⟩ + 0 ∧
    (0 : G).norm < (⟨-28,15⟩ : G).norm ∧
    (1009 : ℤ) = 28^2 + 15^2 := by
  refine ⟨by norm_num, ?_⟩
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables1.Divisions

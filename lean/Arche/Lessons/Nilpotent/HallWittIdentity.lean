import Arche.Lessons.Nilpotent.CommutatorSubgroupBasics
import Mathlib.Tactic

/-! The Hall–Witt identity, with `rcomm a b = a⁻¹ b⁻¹ a b` and `cj a g = g⁻¹ a g`. -/

namespace Arche.Lessons.Nilpotent.HallWittIdentity

open CommutatorSubgroupBasics

variable {G : Type*} [Group G]

/-- The word `u = x z x⁻¹ y x`. The words `v` and `w` are `u` after the substitution
`x → y → z → x`, once and twice. -/
def word (x y z : G) : G := x * z * x⁻¹ * y * x

theorem word_v (x y z : G) : word y z x = y * x * y⁻¹ * z * y := rfl

theorem word_w (x y z : G) : word z x y = z * y * z⁻¹ * x * z := rfl

/-- `[x, y⁻¹, z] ^ y = u⁻¹ v`. -/
theorem factor_eq (x y z : G) :
    cj (rcomm (rcomm x y⁻¹) z) y = (word x y z)⁻¹ * word y z x := by
  have inv : (rcomm x y⁻¹)⁻¹ = y * x⁻¹ * y⁻¹ * x := by simp [rcomm, mul_assoc]
  have triple : rcomm (rcomm x y⁻¹) z =
      y * x⁻¹ * y⁻¹ * x * z⁻¹ * (x⁻¹ * y * x * y⁻¹) * z := by
    rw [rcomm, inv]; simp [rcomm]
  rw [triple]
  simp [cj, word, mul_assoc]

/-- Certifies `grp.nilpotent.hall-witt.proof-three-words-that-telescope`. -/
theorem three_words_that_telescope {G : Type*} [Group G] (x y z : G) :
    cj (rcomm (rcomm x y⁻¹) z) y * cj (rcomm (rcomm y z⁻¹) x) z *
      cj (rcomm (rcomm z x⁻¹) y) x = 1 := by
  rw [factor_eq x y z, factor_eq y z x, factor_eq z x y]
  group

end Arche.Lessons.Nilpotent.HallWittIdentity

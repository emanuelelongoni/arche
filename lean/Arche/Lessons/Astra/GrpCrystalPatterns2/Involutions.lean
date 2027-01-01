import Arche.Lessons.Astra.GrpCrystalPatterns2.Shared
import Arche.Lessons.Linear.FiniteOrderIntegerMatrices

/-! The two order-two groups separated by reduction modulo two. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Involutions

open Matrix Shared Arche.Lessons.Linear.FiniteOrderIntegerMatrices
open scoped Classical
noncomputable section

def diagSign : IntGL 2 :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩

def swap : IntGL 2 :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

abbrev D := Subgroup.zpowers diagSign
abbrev W := Subgroup.zpowers swap

theorem cards : Nat.card D = 2 ∧ Nat.card W = 2 := by
  rw [D,W,Nat.card_zpowers,Nat.card_zpowers]
  constructor
  · apply orderOf_eq_prime
    · rw [pow_two]; apply Units.ext; decide
    · intro h
      have := congrArg Units.val h
      exact (by decide : diagSign.val ≠ (1 : IntGL 2).val) this
  · apply orderOf_eq_prime
    · rw [pow_two]; apply Units.ext; decide
    · intro h
      have := congrArg Units.val h
      exact (by decide : swap.val ≠ (1 : IntGL 2).val) this

theorem mod_two : reduce 2 diagSign = 1 ∧ reduce 2 swap ≠ 1 := by
  rw [ne_eq,kernel_iff,kernel_iff]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [diagSign,Matrix.one_apply]
  · intro h
    have e := h 0 1
    norm_num [swap,Matrix.one_apply] at e

def Comparison : Prop :=
  Nat.card D = 2 ∧ Nat.card W = 2 ∧ Nonempty (D ≃* W) ∧
  reduce 2 diagSign = 1 ∧ reduce 2 swap ≠ 1 ∧
  ¬∃ U : IntGL 2, ∀ g, g ∈ D ↔ U⁻¹ * g * U ∈ W

theorem comparison : Comparison := by
  refine ⟨cards.1,cards.2,⟨mulEquivOfPrimeCardEq cards.1 cards.2⟩,mod_two.1,mod_two.2,?_⟩
  rintro ⟨U,h⟩
  have m : U * swap * U⁻¹ ∈ D := by
    rw [h]
    simp [mul_assoc]
  obtain ⟨k,e⟩ := Subgroup.mem_zpowers_iff.mp m
  have r := congrArg (reduce 2) e.symm
  rw [map_zpow, mod_two.1, _root_.one_zpow, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul,
    one_mul] at r
  exact mod_two.2 (mul_left_cancel (r.trans (mul_one _).symm))

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Involutions

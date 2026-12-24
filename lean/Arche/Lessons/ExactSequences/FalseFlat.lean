import Mathlib

namespace Arche.Lessons.ExactSequences.FalseFlat

open Function
/-- mod.exact.false-flat.witness. Coordinates of the image of one. -/
theorem certificate : Module.Flat ℤ ℚ ∧ ¬ Module.Projective ℤ ℚ := by
  constructor
  · apply (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
    exact Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance
  intro hp
  obtain ⟨F, add, modF, free, j, s, hs⟩ := Module.Projective.iff_split.mp hp
  let b := Module.Free.chooseBasis ℤ F
  have divisible (i : Module.Free.ChooseBasisIndex ℤ F) (n : ℤ) (hn : n ≠ 0) :
      n ∣ b.repr (j 1) i := by
    refine ⟨b.repr (j (1 / (n : ℚ))) i, ?_⟩
    have eq : n • (1 / (n : ℚ)) = 1 := by
      rw [zsmul_eq_mul, mul_one_div_cancel (by exact_mod_cast hn)]
    conv => lhs; rw [← eq, map_smul, map_smul]
    rfl
  have vanish : j 1 = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    let a := b.repr (j 1) i
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (divisible i (a.natAbs + 1) (by omega)) (by omega)
  have eq : s (j 1) = 1 := DFunLike.congr_fun hs 1
  simp [vanish] at eq
end Arche.Lessons.ExactSequences.FalseFlat

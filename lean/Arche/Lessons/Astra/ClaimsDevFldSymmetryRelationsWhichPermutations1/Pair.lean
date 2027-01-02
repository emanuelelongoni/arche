import Arche.Developments.WhichPermutations.Claim1

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryRelationsWhichPermutations1.Pair
open Arche.Developments.WhichPermutations.Claim1
open Arche.Lessons.First.W7Symmetry.Square

theorem certificate (c : ℝ) (hp : 0 < c) (hc : c ^ 4 = 2) (π : Equiv.Perm (Fin 4)) :
    (root c (π 0) + root c (π 2) = 0 → root c (π 1) + root c (π 3) = 0) ∧
    (root c (π 0) + root c (π 2) ≠ 0 → root c (π 0) ^ 2 ≠ root c (π 2) ^ 2) ∧
    c ^ 2 = Real.sqrt 2 ∧ (-c) ^ 2 = Real.sqrt 2 ∧
    ∀ σ : L c ≃ₐ[ℚ] L c, (∀ j, (σ (corner c j) : ℂ) = root c (π j)) →
      ∃ s : L c, (s : ℂ) = ↑(Real.sqrt 2) ∧ (σ s : ℂ) = root c (π 0) ^ 2 ∧
        (σ (iL c) : ℂ) = root c (π 1) / root c (π 0) := by
  have sq : c ^ 2 = Real.sqrt 2 := by
    rw [← hc, show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg c)]
  refine ⟨?_, ?_, sq, by rw [neg_sq, sq], ?_⟩
  · rw [sum_zero hp, sum_zero hp]
    exact (by decide : ∀ p : Equiv.Perm (Fin 4), p 2 = p 0 + 2 → p 3 = p 1 + 2) π
  · intro ne eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h | h
    · exact absurd (π.injective (root_injective hp h)) (by decide)
    · exact ne (eq_neg_iff_add_eq_zero.mp h)
  · intro σ h
    refine ⟨cL c ^ 2, ?_, ?_, ?_⟩
    · change (c : ℂ) ^ 2 = _
      exact_mod_cast sq
    · rw [map_pow, ← h 0]
      rfl
    · have nz : cL c ≠ 0 := by
        intro e
        have z : (c : ℂ) = 0 := congrArg Subtype.val e
        exact hp.ne' (by exact_mod_cast z)
      have ns : (σ (cL c) : ℂ) ≠ 0 := by
        intro e
        exact nz (σ.injective (by rw [map_zero]; exact Subtype.ext e))
      rw [← h 1, ← h 0, show corner c 0 = cL c from rfl, eq_div_iff ns]
      change _ = (σ (iL c * cL c) : ℂ)
      rw [map_mul]
      rfl

end Arche.Lessons.Astra.ClaimsDevFldSymmetryRelationsWhichPermutations1.Pair

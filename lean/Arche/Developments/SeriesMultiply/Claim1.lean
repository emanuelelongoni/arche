import Arche.Lessons.First.W9Series.Sicherman

set_option autoImplicit false

namespace Arche.Developments.SeriesMultiply.Claim1

open Polynomial Arche.Lessons.First.W9Series.Sicherman

/-!
Certificate for the claim `m1` of `dev.comb.genfun.operations.series-multiply`, stated in the opening
and in the sections "A die that can be multiplied" and "Back to the dice".

A die is a map from its six faces to the whole numbers: `ordinary` carries 1,2,3,4,5,6, `small`
carries 1,2,2,3,3,4 and `large` carries 1,3,4,5,6,8. `rolls a b s` is the number of pairs of faces
with the sum `s`, and `P a` is the sum of `X^z` over the numbers `z` on the faces of `a`.
-/

/-- The claim `m1`. -/
theorem certificate :
    -- what the dice carry, and that there are 36 pairs of faces
    (ordinary = ![1, 2, 3, 4, 5, 6] ∧ small = ![1, 2, 2, 3, 3, 4] ∧ large = ![1, 3, 4, 5, 6, 8] ∧
      Fintype.card (Fin 6 × Fin 6) = 36) ∧
    -- every sum occurs as often as with two ordinary dice
    (∀ s, rolls small large s = rolls ordinary ordinary s) ∧
    -- the numbers for the sums 2, ..., 12
    (∀ i : Fin 11, rolls small large (i + 2) = ![1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1] i) ∧
    -- the polynomial of the ordinary die and its factors
    (P ordinary = X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 ∧
      (X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 : ℤ[X]) =
        X * (1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2)) ∧
    -- the two products for the strange dice
    (P small = X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 ∧
      (X * (1 + X) * (1 + X + X ^ 2) : ℤ[X]) = X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4) ∧
    (P large = X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8 ∧
      (X * (1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2) ^ 2 : ℤ[X]) =
        X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8) ∧
    -- the values of the four factors at 1
    ((X : ℤ[X]).eval 1 = 1 ∧ (1 + X : ℤ[X]).eval 1 = 2 ∧ (1 + X + X ^ 2 : ℤ[X]).eval 1 = 3 ∧
      (1 - X + X ^ 2 : ℤ[X]).eval 1 = 1) ∧
    -- the two quadratic factors have no whole zero
    (∀ z : ℤ, 1 + z + z ^ 2 ≠ 0 ∧ 1 - z + z ^ 2 ≠ 0) ∧
    -- the two coins
    ((X + X ^ 2) * (X + X ^ 3) : ℤ[X]) = X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 := by
  have hs : (X * (1 + X) * (1 + X + X ^ 2) : ℤ[X]) = X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 := by ring
  have hl : (X * (1 + X) * (1 + X + X ^ 2) * (1 - X + X ^ 2) ^ 2 : ℤ[X]) =
      X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 8 := by ring
  refine ⟨⟨rfl, rfl, rfl, by simp⟩, (translate small large).2 ?_, by decide,
    ⟨P_ordinary, P_ordinary.symm.trans factored⟩, ⟨?_, hs⟩, ⟨P_large.trans hl, hl⟩, ?_,
    fun z => ⟨fun h => ?_, fun h => ?_⟩, by ring⟩
  · rw [P_small, P_large, factored]; ring
  · rw [P_small, pow_zero, mul_one, hs]
  · norm_num
  -- `z + z^2` and `z^2 - z` are even
  · obtain ⟨k, hk⟩ := Int.even_mul_succ_self z
    have : 1 + 2 * k = 0 := by linear_combination h - hk
    omega
  · obtain ⟨k, hk⟩ := Int.even_mul_pred_self z
    have : 1 + 2 * k = 0 := by linear_combination h - hk
    omega

end Arche.Developments.SeriesMultiply.Claim1

import Arche.Developments.MassesAndWater.SharedA

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.geo.affine.ceva.masses-and-water`, stated in the section "Once
round the triangle". The plane plays no part: `B` and `C` are two different points of any affine space.
-/

namespace Arche.Developments.MassesAndWater.Claim2

open PointsWithoutOrigin.Claim2 (average)
open PointsWithoutOrigin.Claim4 (line)
open SharedA

/-- The claim `m2`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] :
    -- let `D` be a point of the line `BC`, not a corner
    (∀ B C : X, B ≠ C → ∀ D ∈ line K B C, D ≠ B → D ≠ C →
      -- there are masses `b`, `c`, not 0, with `b + c` not 0 and `(b + c)D = bB + cC`
      (∃ b c : K, b ≠ 0 ∧ c ≠ 0 ∧ b + c ≠ 0 ∧
        ∀ O : X, (b + c) • (D -ᵥ O : V) = b • (B -ᵥ O) + c • (C -ᵥ O)) ∧
      -- for all such masses `D = b/(b + c) B + c/(b + c) C` and `D - B = (c/b)(C - D)`
      ∀ b c : K, b ≠ 0 → c ≠ 0 → b + c ≠ 0 →
        ((∀ O : X, (b + c) • (D -ᵥ O : V) = b • (B -ᵥ O) + c • (C -ᵥ O)) ↔
          ∀ O : X, D = average ![b / (b + c), c / (b + c)] ![B, C] O) ∧
        ((∀ O : X, (b + c) • (D -ᵥ O : V) = b • (B -ᵥ O) + c • (C -ᵥ O)) →
          (D -ᵥ B : V) = (c / b) • (C -ᵥ D))) ∧
    -- three numbers that are not 0 are `c/b`, `a/c`, `b/a` if and only if their product is 1
    (∀ p q r : K, p ≠ 0 → q ≠ 0 → r ≠ 0 →
      ((∃ a b c : K, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ p = c / b ∧ q = a / c ∧ r = b / a) ↔
        p * q * r = 1)) := by
  refine ⟨fun B C _ D hD hDB hDC => ⟨?_, fun b c hb _ hbc => ⟨?_, fun h => ?_⟩⟩,
    fun p q r hp hq hr => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨t, rfl⟩ := hD
    have h0 : t ≠ 0 := by rintro rfl; simp at hDB
    have h1 : 1 - t ≠ 0 := by
      intro h
      rw [← sub_eq_zero.1 h] at hDC
      simp at hDC
    refine ⟨1 - t, t, h1, h0, by simp, fun O => ?_⟩
    rw [vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right C B O]
    module
  · exact (and_iff_right hbc).symm.trans (isBalance_iff hbc)
  · have h1 := IsBalance.vsub_left ⟨hbc, h⟩
    rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ hb]
  · rintro ⟨a, b, c, ha, hb, hc, rfl, rfl, rfl⟩
    field_simp
  · -- `b = 1`, the first number gives `c`, the second gives `a`, and the third is right by itself
    refine ⟨q * p, 1, p, mul_ne_zero hq hp, one_ne_zero, hp, by simp, by field_simp, ?_⟩
    rw [eq_div_iff (mul_ne_zero hq hp)]
    linear_combination h

end Arche.Developments.MassesAndWater.Claim2

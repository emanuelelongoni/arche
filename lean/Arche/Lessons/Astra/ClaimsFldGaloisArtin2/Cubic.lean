import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Cubic
noncomputable section

open IntermediateField Module Polynomial

def root : ℝ := (2:ℝ) ^ (1/3:ℝ)

abbrev E := ℚ⟮root⟯

theorem cube_root :
    root^3 = 2 ∧ finrank ℚ E = 3 ∧ ∀ e : E ≃+* E, e = RingEquiv.refl E := by
  have cube : root^3 = 2 := by
    simpa [root] using Real.rpow_inv_natCast_pow (x := 2) (by norm_num) (by decide : 3 ≠ 0)
  have unique : ∀ t : ℝ, t^3 = 2 → t = root := fun _ h =>
    (Odd.strictMono_pow (show Odd 3 by decide)).injective (h.trans cube.symm)
  have no : ∀ q : ℚ, q^3 ≠ 2 := by
    intro q h
    have irr : Irrational root := by unfold root; norm_num
    exact irr.ne_rat q (unique q (by exact_mod_cast h)).symm
  have monic : (X^3 - C (2:ℚ)).Monic := monic_X_pow_sub_C _ (by decide)
  have zero : aeval root (X^3 - C (2:ℚ)) = 0 := by simp [cube]
  have int : IsIntegral ℚ root := ⟨_,monic,zero⟩
  refine ⟨cube,?_,fun e => ?_⟩
  · rw [adjoin.finrank int, ← minpoly.eq_of_irreducible_of_monic
      (irreducible_X_pow_sub_C_of_prime Nat.prime_three no) zero monic,natDegree_X_pow_sub_C]
  · have eq : e.toRatAlgEquiv.toAlgHom = AlgHom.id ℚ E := by
      apply adjoin_algHom_ext
      rintro x (rfl : x = root)
      let r : E := AdjoinSimple.gen ℚ root
      have h : r^3 = 2 := by
        apply Subtype.ext
        change root^3 = E.val 2
        rw [map_ofNat, cube]
      apply Subtype.ext
      change ((e r : E):ℝ) = root
      apply unique
      change E.val (e r) ^ 3 = 2
      rw [← map_pow,← map_pow,h,map_ofNat,map_ofNat]
    exact RingEquiv.ext fun x => DFunLike.congr_fun eq x

end
end Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Cubic

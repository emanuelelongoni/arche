import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Fixed
noncomputable section

open Module Polynomial

variable (G L : Type*) [Group G] [Field L] [MulSemiringAction G L] [Fintype G]
local notation "K" => FixedPoints.subfield G L

/- The quotient by the stabilizer indexes the distinct orbit points once each. -/
set_option backward.isDefEq.respectTransparency.types false in
theorem orbit (x : L) :
    (minpoly K x).map (algebraMap K L) = prodXSubSMul G L x := by
  classical
  rw [← FixedPoints.minpoly_eq_minpoly, FixedPoints.minpoly, FixedPoints.coe_algebraMap,
    ← Subfield.toSubring_subtype_eq_subtype]
  exact Polynomial.map_toSubring _ _ _

variable [FaithfulSMul G L]

theorem test (M : Subfield L) [FiniteDimensional M L] (inc : M ≤ K)
    (bound : finrank M L ≤ Fintype.card G) : M = K := by
  have tower := Subfield.relfinrank_mul_finrank_top inc
  rw [FixedPoints.finrank_eq_card] at tower
  have pos : 0 < finrank M L := finrank_pos
  refine le_antisymm inc (Subfield.relfinrank_eq_one_iff.mp ?_)
  have upper : M.relfinrank K ≤ 1 := by
    apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := G))
    rw [tower,one_mul]
    exact bound
  have ne : M.relfinrank K ≠ 0 := by
    intro z
    rw [z,zero_mul] at tower
    exact pos.ne tower
  omega

theorem ring (T : L →ₗ[K] L) :
    ∃! c : G → L, ∀ x : L, T x = ∑ σ : G, c σ * (σ • x) := by
  let v : G → (L →ₗ[K] L) := fun σ => (MulSemiringAction.toAlgHom K L σ).toLinearMap
  have ind : LinearIndependent L v :=
    (linearIndependent_toLinearMap K L L).comp _ (FixedPoints.toAlgHom_bijective G L).1
  have card : Fintype.card G = finrank L (L →ₗ[K] L) := by
    rw [finrank_linearMap_self,FixedPoints.finrank_eq_card]
  let b := basisOfLinearIndependentOfCardEqFinrank ind card
  have bv : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨fun σ => b.repr T σ,fun x => ?_,fun c h => ?_⟩
  · have eq := b.sum_repr T
    rw [bv] at eq
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using!
      DFunLike.congr_fun eq.symm x
  · have e : T = ∑ σ, c σ • b σ := by
      ext x
      rw [bv,LinearMap.sum_apply]
      exact h x
    rw [e]
    exact (b.repr_sum_self c).symm

end
end Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Fixed

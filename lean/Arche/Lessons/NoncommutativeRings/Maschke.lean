import Mathlib

namespace Arche.Lessons.NoncommutativeRings.Maschke

open Module LinearMap Submodule
noncomputable section

open MonoidAlgebra
open scoped MonoidAlgebra
/-- ring.noncomm.maschke.proof -/
theorem average (K G M : Type*) [Field K] [Group G] [Finite G]
    [AddCommGroup M] [Module K[G] M] (h : (Nat.card G : K) ≠ 0) :
    IsSemisimpleModule K[G] M := by
  classical
  let := Fintype.ofFinite G
  let : Module K M := .compHom M (algebraMap K K[G])
  have := IsScalarTower.of_compHom K K[G] M
  refine { exists_isCompl := ?_ }
  intro N
  let p := (N.subtype.restrictScalars K).leftInverse
  have hp : ∀ n : N, p (N.subtype n) = n :=
    LinearMap.leftInverse_apply_of_inj (ker_eq_bot.mpr N.subtype_injective)
  let s := ∑ g : G, p.conjugate g⁻¹
  have fixes (n : N) : s n = (Nat.card G : K) • n := by
    change s (N.subtype n) = _
    simp only [s, LinearMap.sum_apply, LinearMap.conjugate_i p N.subtype hp]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, Nat.cast_smul_eq_nsmul]
  let S : M →ₗ[K[G]] N := MonoidAlgebra.equivariantOfLinearOfComm s fun a x => by
    simp only [s, LinearMap.sum_apply, Finset.smul_sum, conjugate_apply, inv_inv]
    refine Fintype.sum_bijective (a⁻¹ * ·) (Group.mulLeft_bijective _) _ _ fun i => ?_
    simp only [smul_smul, single_mul_single, mul_inv_rev, inv_inv, mul_inv_cancel_left, one_mul]
  let q := (Nat.card G : K)⁻¹ • S
  have hq (n : N) : q n = n := by
    change (Nat.card G : K)⁻¹ • s n = n
    rw [fixes, inv_smul_smul₀ h]
  exact ⟨ker q, LinearMap.isCompl_of_proj hq⟩

end
end Arche.Lessons.NoncommutativeRings.Maschke

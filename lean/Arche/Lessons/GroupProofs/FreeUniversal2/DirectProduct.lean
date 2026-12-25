import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.DirectProduct

/-- In a free group of any rank a nonzero power of a nonidentity element is not the identity. -/
theorem zpow_ne_one {F : Type*} [Group F] [IsFreeGroup F] {w : F} (hw : w ≠ 1) {n : ℤ}
    (hn : n ≠ 0) : w ^ n ≠ 1 :=
  fun h => hn ((IsMulTorsionFree.zpow_eq_one_iff_right hw).mp h)

/-- `grp.free.free-group-no-nontrivial-direct-product.proof-compare-common-powers-of-two-factors`.
A free group of any rank is not isomorphic to a direct product of two nontrivial groups. -/
theorem no_nontrivial_direct_product {F A B : Type*} [Group F] [IsFreeGroup F] [Group A] [Group B]
    [Nontrivial A] [Nontrivial B] : IsEmpty (A × B ≃* F) := by
  refine ⟨fun θ => ?_⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  -- the images `s` and `t` of `a` and `b`
  have hs : θ (a, 1) ≠ 1 := by simpa using ha
  have ht : θ (1, b) ≠ 1 := by simpa using hb
  have hcomm : Commute (θ (a, 1)) (θ (1, b)) :=
    Commute.map (show Commute ((a, 1) : A × B) (1, b) from Prod.ext (by simp) (by simp)) θ
  obtain ⟨w, i, j, hi, hj⟩ := IsFreeGroup.commute_iff_exists_zpow.mp hcomm
  have hi0 : i ≠ 0 := by rintro rfl; exact hs (by simpa using hi)
  have hj0 : j ≠ 0 := by rintro rfl; exact ht (by simpa using hj)
  -- the common power `s ^ j = t ^ i = w ^ (i * j)`
  have hsw : θ (a, 1) ^ j = w ^ (i * j) := by rw [hi, zpow_mul]
  have htw : θ (1, b) ^ i = w ^ (i * j) := by rw [hj, mul_comm, zpow_mul]
  -- it lies in both factors, so it is trivial
  have hcommon : ((a, 1) : A × B) ^ j = (1, b) ^ i :=
    θ.injective (by rw [map_zpow, map_zpow, hsw, htw])
  have haj : a ^ j = 1 := by simpa using congrArg Prod.fst hcommon
  have hw1 : w ^ (i * j) = 1 := by
    rw [← hsw, ← map_zpow, Prod.pow_mk, haj, one_zpow]
    exact map_one θ
  -- torsion-freeness forces `w = 1`
  have hw : w = 1 := by
    by_contra hw
    exact zpow_ne_one hw (mul_ne_zero hi0 hj0) hw1
  exact hs (by rw [hi, hw, one_zpow])

end Arche.Lessons.GroupProofs.FreeUniversal2.DirectProduct

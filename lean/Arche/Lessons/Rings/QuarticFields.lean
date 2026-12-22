import Arche.Lessons.Rings.SplittingFamilies

noncomputable section
namespace Arche.SplitFamily
open Polynomial IntermediateField Complex

theorem squareField (r : ℂ) (hr : r^2 = 2) :
    (X^2-C (2:ℚ)).rootSet ℂ = {r,-r} ∧
    Minimal (splitsOver {X^2-C (2:ℚ)}) ℚ⟮r⟯ := by
  have roots : (X^2-C (2:ℚ)).rootSet ℂ = {r,-r} := by
    ext x
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by decide : 0 < 2) _)]
    simp only [map_sub,map_pow,aeval_X,map_ofNat,Set.mem_insert_iff,Set.mem_singleton_iff]
    rw [← hr, sq_sub_sq, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, or_comm]
  refine ⟨roots, single _ _ ?_⟩
  rw [roots]
  refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
  · rintro x (rfl | hx)
    · exact mem_adjoin_simple_self _ _
    · change x = -r at hx
      exact hx.symm ▸ neg_mem (mem_adjoin_simple_self ℚ r)
  · exact Set.singleton_subset_iff.mpr (subset_adjoin ℚ _ (Set.mem_insert _ _))

def cross (z : ℂ) : Set ℂ := {z,-z,I*z,-(I*z)}

theorem crossRoots (c : ℚ) (z : ℂ) (hz : z^4 = algebraMap ℚ ℂ c) :
    (X^4-C c).rootSet ℂ = cross z := by
  ext x
  rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by decide : 0 < 4) _)]
  simp only [map_sub,map_pow,aeval_X,aeval_C,cross,Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have e : x^4 - z^4 = (x-z)*(x- -z)*((x-I*z)*(x- -(I*z))) := by
    linear_combination z^2*(x^2-z^2)*I_sq
  rw [← hz,e]
  simp only [mul_eq_zero,sub_eq_zero,or_assoc]

theorem crossField (z : ℂ) (hz : z ≠ 0) : adjoin ℚ (cross z) = adjoin ℚ {z,I} := by
  apply le_antisymm
  · have a : z ∈ adjoin ℚ {z,I} := subset_adjoin ℚ _ (by simp)
    have b : I ∈ adjoin ℚ {z,I} := subset_adjoin ℚ _ (by simp)
    apply adjoin_le_iff.mpr
    simp only [cross, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨a,neg_mem a,mul_mem b a,neg_mem (mul_mem b a)⟩
  · have a : z ∈ adjoin ℚ (cross z) := subset_adjoin ℚ _ (by simp [cross])
    have b : I*z ∈ adjoin ℚ (cross z) := subset_adjoin ℚ _ (by simp [cross])
    apply adjoin_le_iff.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨a,by simpa [hz] using div_mem b a⟩

theorem minusField (r : ℂ) (hr : r^4 = 2) :
    (X^4-C (2:ℚ)).rootSet ℂ = cross r ∧
    Minimal (splitsOver {X^4-C (2:ℚ)}) (adjoin ℚ {r,I}) := by
  have h := crossRoots 2 r (by norm_num; exact hr)
  refine ⟨h, single _ _ ?_⟩
  rw [h, crossField r (by rintro rfl; norm_num at hr)]

theorem plusField (r : ℂ) (hr : r^4 = 2) :
    let z := r*(1+I)/r^2
    z^2 = I*r^2 ∧ z^4 = -2 ∧ (X^4+C (2:ℚ)).rootSet ℂ = cross z ∧
    Minimal (splitsOver {X^4+C (2:ℚ)}) (adjoin ℚ {r,I}) ∧
    Minimal (splitsOver {X^4-C (2:ℚ)}) (adjoin ℚ {r,I}) := by
  let z := r*(1+I)/r^2
  have nr : r ≠ 0 := by rintro rfl; norm_num at hr
  have rz : r*z = 1+I := by unfold z; field_simp
  have sq : z^2 = I*r^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nr)
    calc
      _ = (r*z)^2 := (mul_pow ..).symm
      _ = 2*I := by rw [rz]; linear_combination I_sq
      _ = _ := by linear_combination -I*hr
  have h4 : z^4 = -2 := by
    rw [show 4 = 2*2 from rfl, pow_mul, sq, mul_pow, I_sq, ← pow_mul, hr]
    ring
  have nz : z ≠ 0 := by intro h; rw [h] at h4; norm_num at h4
  have roots : (X^4+C (2:ℚ)).rootSet ℂ = cross z := by
    simpa using crossRoots (-2) z (by norm_num; exact h4)
  refine ⟨sq, h4, roots, single _ _ ?_, (minusField r hr).2⟩
  rw [roots, crossField z nz]
  apply le_antisymm
  · have a : r ∈ adjoin ℚ {r,I} := subset_adjoin ℚ _ (by simp)
    have b : I ∈ adjoin ℚ {r,I} := subset_adjoin ℚ _ (by simp)
    apply adjoin_le_iff.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨div_mem (mul_mem a (add_mem (one_mem _) b)) (pow_mem a 2),b⟩
  · have a : z ∈ adjoin ℚ {z,I} := subset_adjoin ℚ _ (by simp)
    have b : I ∈ adjoin ℚ {z,I} := subset_adjoin ℚ _ (by simp)
    apply adjoin_le_iff.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨by simpa [← rz, nz] using div_mem (add_mem (one_mem _) b) a,b⟩

end Arche.SplitFamily

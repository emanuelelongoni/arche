import Arche.Lessons.Rings.SplittingFamilies
import Arche.Lessons.CubeRoutes

noncomputable section
namespace Arche.SplitFamily
open Polynomial IntermediateField Complex

def d : ℂ := I * (Real.sqrt 3 : ℂ)

theorem dSquare : d^2 = -3 := by
  have h : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [d, mul_pow, I_sq, h]
  ring

theorem cubeField :
    CubeRoutes.ζ = (-1+d)/2 ∧ CubeRoutes.E = adjoin ℚ {CubeRoutes.a,CubeRoutes.ζ} ∧
    CubeRoutes.E = adjoin ℚ {CubeRoutes.a,d} ∧
    Minimal (splitsOver {RootChoices.cubic}) (adjoin ℚ {CubeRoutes.a,d}) := by
  have hz : CubeRoutes.ζ = (-1+d)/2 := by
    have e : CubeRoutes.ζ = exp (((Real.pi - Real.pi / 3 : ℝ) : ℂ) * I) := by
      unfold CubeRoutes.ζ
      push_cast
      congr 1
      ring
    rw [e]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_pi_div_three]
      simp [d]; ring
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_pi_div_three]
      simp [d]
  have he : CubeRoutes.E = adjoin ℚ {CubeRoutes.a,d} := by
    rw [CubeRoutes.recover]
    apply le_antisymm
    · have a : CubeRoutes.a ∈ adjoin ℚ {CubeRoutes.a,d} := subset_adjoin ℚ _ (by simp)
      have b : d ∈ adjoin ℚ {CubeRoutes.a,d} := subset_adjoin ℚ _ (by simp)
      apply adjoin_le_iff.mpr
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,hz]
      exact ⟨a, div_mem (add_mem (neg_mem (one_mem _)) b) (by norm_num)⟩
    · have a : CubeRoutes.a ∈ adjoin ℚ {CubeRoutes.a,CubeRoutes.ζ} := subset_adjoin ℚ _ (by simp)
      have b : CubeRoutes.ζ ∈ adjoin ℚ {CubeRoutes.a,CubeRoutes.ζ} := subset_adjoin ℚ _ (by simp)
      apply adjoin_le_iff.mpr
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
      have hd : d = CubeRoutes.ζ + CubeRoutes.ζ + 1 := by rw [hz]; ring
      exact ⟨a,hd.symm ▸ add_mem (add_mem b b) (one_mem _)⟩
  exact ⟨hz,CubeRoutes.recover,he,single _ _ he⟩

theorem unity :
    let b := (-1+d)/2
    let c := (-1-d)/2
    (X^3-C (1:ℚ)).rootSet ℂ = {1,b,c} ∧ b+c = -1 ∧ b-c = d ∧
    Minimal (splitsOver {X^3-C (1:ℚ)}) ℚ⟮d⟯ := by
  let b := (-1+d)/2
  let c := (-1-d)/2
  have hd : b-c = d := by unfold b c; ring
  have h : (X^3-C (1:ℚ)).rootSet ℂ = {1,b,c} := by
    ext x
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero (by decide : 0 < 3) _)]
    simp only [map_sub,map_pow,aeval_X,map_one,Set.mem_insert_iff,Set.mem_singleton_iff]
    have e : x^3 - 1 = (x-1)*((x-b)*(x-c)) := by
      unfold b c
      linear_combination ((x-1)/4)*dSquare
    rw [e]
    simp only [mul_eq_zero, sub_eq_zero]
  refine ⟨h,by ring,hd,single _ _ ?_⟩
  rw [h]
  apply le_antisymm
  · have a := mem_adjoin_simple_self ℚ d
    have t : (2:ℂ) ∈ ℚ⟮d⟯ := by simp
    apply adjoin_le_iff.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨one_mem _,div_mem (add_mem (neg_mem (one_mem _)) a) t,
      div_mem (sub_mem (neg_mem (one_mem _)) a) t⟩
  · have u : b ∈ adjoin ℚ {1,b,c} := subset_adjoin ℚ _ (by simp)
    have v : c ∈ adjoin ℚ {1,b,c} := subset_adjoin ℚ _ (by simp)
    exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (hd ▸ sub_mem u v))

end Arche.SplitFamily

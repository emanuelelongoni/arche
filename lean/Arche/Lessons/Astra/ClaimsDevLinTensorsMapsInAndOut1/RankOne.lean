import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinTensorsMapsInAndOut1.RankOne

open Module.End

theorem certificate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] K) (w : V) :
    let T : Module.End K V := f.smulRight w
    T ^ 2 = f w • T ∧
    (f w ≠ 0 → ∀ μ : K, HasEigenvalue T μ ↔ μ = f w ∨ (μ = 0 ∧ 1 < Module.rank K V)) ∧
    (f w = 0 → T ^ 2 = 0) := by
  intro T
  have sqT : T ^ 2 = f w • T := by
    ext v
    simp [T, sq, smul_smul, mul_comm]
  refine ⟨sqT, ?_, fun h => by rw [sqT,h,zero_smul]⟩
  intro hw μ
  have wn : w ≠ 0 := by rintro rfl; simp at hw
  constructor
  · intro he
    obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    have eq : f v • w = μ • v := hv.apply_eq_smul
    by_cases hz : f v = 0
    · rw [hz,zero_smul] at eq
      refine Or.inr ⟨(smul_eq_zero.mp eq.symm).resolve_right hv.2, ?_⟩
      by_contra! h
      obtain ⟨u,hu⟩ := rank_le_one_iff.mp h
      obtain ⟨r,hr⟩ := hu w
      obtain ⟨s,hs⟩ := hu v
      have fu : f u ≠ 0 := by
        intro h0
        apply hw
        rw [← hr,map_smul,h0,smul_zero]
      rw [← hs,map_smul,smul_eq_mul] at hz
      exact hv.2 (by rw [← hs,(mul_eq_zero.mp hz).resolve_right fu,zero_smul])
    · apply Or.inl
      have e := congrArg f eq
      rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm μ] at e
      exact (mul_left_cancel₀ hz e).symm
  · rintro (rfl | ⟨rfl,hd⟩)
    · exact hasEigenvalue_of_hasEigenvector (x := w) ⟨mem_eigenspace_iff.mpr rfl,wn⟩
    · by_contra he
      apply hd.not_ge
      refine rank_le_one_iff.mpr ⟨w,fun v => ⟨f v / f w, ?_⟩⟩
      by_contra ne
      apply he
      refine hasEigenvalue_of_hasEigenvector (x := (f v / f w) • w - v)
        ⟨mem_eigenspace_iff.mpr ?_, sub_ne_zero.mpr ne⟩
      simp [T,div_mul_cancel₀ _ hw]

end Arche.Lessons.Astra.ClaimsDevLinTensorsMapsInAndOut1.RankOne

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn2.Relations
open TensorProduct Module Submodule
noncomputable section

abbrev V := ℤ × ℤ × ℤ
def v : V := (6,10,15)
def rel : Submodule ℤ V := ℤ ∙ v
abbrev M := V ⧸ rel

/-- Applying (x,y,z) ↦ x+y-z to the relation gives 1 over every field. -/
theorem dimensionOverFields (K : Type) [Field K] : finrank K (K ⊗[ℤ] M) = 2 := by
  have e : Function.Exact (rel.subtype.baseChange K) (rel.mkQ.baseChange K) :=
    lTensor_exact K (LinearMap.exact_subtype_mkQ rel) (Submodule.mkQ_surjective _)
  have h := (rel.mkQ.baseChange K).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.baseChange_surjective K
    (Submodule.mkQ_surjective _)), finrank_top, e.linearMap_ker_eq, LinearMap.range_baseChange,
    Submodule.range_subtype, Module.finrank_baseChange (M' := V), Module.finrank_prod,
    Module.finrank_prod] at h
  have hspan : rel.baseChange K = K ∙ ((1:K) ⊗ₜ[ℤ] v) := by
    refine Eq.trans (Submodule.baseChange_span (R := ℤ) K ({v} : Set V)) ?_
    rw [Set.image_singleton]
    rfl
  let L : V →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ (ℤ × ℤ) +
    (LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ (ℤ × ℤ))
  have hL : L v = 1 := by decide
  have hn : (1:K) ⊗ₜ[ℤ] v ≠ 0 := by
    intro eq
    have h' := congrArg (fun z => TensorProduct.rid ℤ K (L.baseChange K z)) eq
    simp [hL] at h'
  rw [hspan, finrank_span_singleton hn] at h
  simpa [M] using h

abbrev W := ℤ × ℤ
def r : W := (6,-9)
def R : Submodule ℤ W := ℤ ∙ r
abbrev N := W ⧸ R
def point (a b : ℤ) : N := R.mkQ (a,b)

lemma killed (w : W) (n : ℤ) (hw : (3:ℤ) • w = n • r) :
    (1:ℚ) ⊗ₜ[ℤ] R.mkQ w = 0 := by
  have h : (3:ℤ) • R.mkQ w = 0 := by
    rw [← map_smul,hw]
    exact (Submodule.Quotient.mk_eq_zero R).mpr (mem_span_singleton.mpr ⟨n,rfl⟩)
  calc
    _ = ((3:ℤ) • (1/3:ℚ)) ⊗ₜ[ℤ] R.mkQ w := by norm_num [zsmul_eq_mul]
    _ = 0 := by rw [smul_tmul, h, tmul_zero]

/-- A linear functional killing the relation detects both surviving options. -/
lemma survives (a b : ℤ) (hne : 3*a+2*b ≠ 0) : (1:ℚ) ⊗ₜ[ℤ] point a b ≠ 0 := by
  let L : W →ₗ[ℤ] ℤ := (3:ℤ) • LinearMap.fst ℤ ℤ ℤ + (2:ℤ) • LinearMap.snd ℤ ℤ ℤ
  have hR : R ≤ LinearMap.ker L := (span_singleton_le_iff_mem r _).mpr
    (LinearMap.mem_ker.mpr (show L r = 0 by decide))
  let φ := R.liftQ L hR
  have he : φ (point a b) = 3*a+2*b := by
    change L (a,b) = _
    simp [L]
  intro h
  have h' := congrArg (fun z => TensorProduct.rid ℤ ℚ (φ.baseChange ℚ z)) h
  simp only [LinearMap.baseChange_tmul, TensorProduct.rid_tmul, he, zsmul_eq_mul,
    mul_one, map_zero, Int.cast_eq_zero] at h'
  exact hne h'

theorem whichDie :
    (1:ℚ) ⊗ₜ[ℤ] point 2 (-3) = 0 ∧
    (1:ℚ) ⊗ₜ[ℤ] point 1 (-1) ≠ 0 ∧
    (1:ℚ) ⊗ₜ[ℤ] point 4 (-6) = 0 ∧
    (1:ℚ) ⊗ₜ[ℤ] point 3 0 ≠ 0 :=
  ⟨killed (2,-3) 1 (by decide), survives _ _ (by decide),
    killed (4,-6) 2 (by decide), survives _ _ (by decide)⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn2.Relations

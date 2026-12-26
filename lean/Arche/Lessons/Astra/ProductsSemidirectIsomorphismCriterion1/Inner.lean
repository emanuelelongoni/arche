import Arche.Lessons.Products.SemidirectIsomorphismCriterion

namespace Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Inner
open Arche.Lessons.Products.SemidirectIsomorphismCriterion
open Arche.Lessons.Products.SemidirectProducts

variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)
local notation "S" => N ⋊[φ] H
local notation "ι" => (SemidirectProduct.inl : N →* S)

theorem certificate (t : H →* N) (inner : ∀ h n, φ h n = t h * n * (t h)⁻¹) :
    ∃ θ : S ≃* N × H, ∃ K : Subgroup S,
      (∀ n h, θ ⟨n,h⟩ = (n * t h,h)) ∧
      (∀ m h, θ.symm (m,h) = ⟨m * (t h)⁻¹,h⟩) ∧
      (∀ x, x ∈ K ↔ ∃ h, x = ⟨(t h)⁻¹,h⟩) ∧
      (∀ x, x ∈ K ↔ (θ x).1 = 1) ∧
      (∀ x, x ∈ (ι).range ↔ (θ x).2 = 1) ∧
      K.Normal ∧ (ι).range.IsComplement' K ∧
      (∀ x ∈ K, ∀ y ∈ (ι).range, Commute x y) := by
  let θ := criterionInnerByUniversalProperty φ t inner
  let K := (criterionShearedComplement φ t inner).range
  have hk (x : S) : x ∈ K ↔ (θ x).1 = 1 :=
    criterionShearedComplementExactlyPreimage φ t inner x
  have hn (x : S) : x ∈ (ι).range ↔ (θ x).2 = 1 := by
    rw [semidirectMemBase, show θ x = _ from criterionInnerUniversalFormula φ t inner x]
  refine ⟨θ, K, fun n h => criterionInnerUniversalFormula φ t inner ⟨n,h⟩,
    fun _ _ => rfl, ?_, hk, hn, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨h,rfl⟩
  · have eq : K = ((MonoidHom.fst N H).comp θ.toMonoidHom).ker :=
      Subgroup.ext hk
    rw [eq]
    infer_instance
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · apply disjoint_iff.mpr
      apply bot_unique
      intro x hx
      apply Subgroup.mem_bot.mpr
      apply θ.injective
      rw [map_one]
      exact Prod.ext ((hk x).mp hx.2) ((hn x).mp hx.1)
    · apply Set.eq_univ_of_forall
      intro x
      refine ⟨θ.symm ((θ x).1,1), (hn _).mpr ?_, θ.symm (1,(θ x).2),
        (hk _).mpr ?_, ?_⟩
      · rw [θ.apply_symm_apply]
      · rw [θ.apply_symm_apply]
      · apply θ.injective
        rw [map_mul, θ.apply_symm_apply, θ.apply_symm_apply]
        exact Prod.ext (mul_one _) (one_mul _)
  · intro x hx y hy
    apply θ.injective
    rw [map_mul, map_mul]
    ext <;> simp [(hk x).mp hx, (hn y).mp hy]
end Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Inner

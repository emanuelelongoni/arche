import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

set_option autoImplicit false

namespace Arche.Developments.AnyValues.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.bases.maps.any-values`, stated at
"So there are two different ways to fail".
-/

/-- The claim `m5`, for a family with any index set, finite or infinite. -/
theorem certificate {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (b : ι → V) :
    -- a dependent family: some choice of values belongs to no linear map
    (¬ LinearIndependent K b → ∃ r : ι → K, ¬ ∃ T : V →ₗ[K] K, ∀ i, T (b i) = r i) ∧
    -- a family that does not span: two different linear maps agree on it
    (Submodule.span K (Set.range b) ≠ ⊤ →
      ∃ S T : V →ₗ[K] K, S ≠ T ∧ ∀ i, S (b i) = T (b i)) := by
  classical
  constructor
  · intro h
    by_contra hr
    push Not at hr
    refine h (linearIndependent_iff'.2 fun s c hc k hk => ?_)
    obtain ⟨T, hT⟩ := hr (Pi.single k 1)
    have h0 := congrArg T hc
    simpa [map_sum, hT, Pi.single_apply, hk] using h0
  · intro h
    obtain ⟨T, hT, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    refine ⟨T, 0, hT, fun i => ?_⟩
    simpa using hle (Submodule.subset_span ⟨i, rfl⟩)

end Arche.Developments.AnyValues.Claim5

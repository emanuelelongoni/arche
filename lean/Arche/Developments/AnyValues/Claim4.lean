import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AnyValues.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.bases.maps.any-values`, stated in the pause on
families that are not independent. A finite combination of a family with index set `ι` is given
by its coefficients `c : ι →₀ K`, of which only finitely many are not 0.
-/

/-- Values can be prescribed on a spanning family exactly when they satisfy its relations. -/
theorem exists_iff {K V Y ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y]
    [Module K Y] (v : ι → V) (hv : Submodule.span K (Set.range v) = ⊤) (w : ι → Y) :
    (∃ T : V →ₗ[K] Y, ∀ i, T (v i) = w i) ↔
      ∀ c : ι →₀ K, (c.sum fun i a => a • v i) = 0 → (c.sum fun i a => a • w i) = 0 := by
  constructor
  · rintro ⟨T, hT⟩ c hc
    have h := congrArg T hc
    simpa [Finsupp.sum, map_sum, hT] using h
  · intro h
    obtain ⟨g, hg⟩ := (Finsupp.linearCombination K v).exists_rightInverse_of_surjective
      (by rw [Finsupp.range_linearCombination, hv])
    have hg' : ∀ x, Finsupp.linearCombination K v (g x) = x := fun x => LinearMap.congr_fun hg x
    refine ⟨(Finsupp.linearCombination K w).comp g, fun i => ?_⟩
    have h0 := h (g (v i) - Finsupp.single i 1) (by
      rw [← Finsupp.linearCombination_apply, map_sub, hg', Finsupp.linearCombination_single,
        one_smul, sub_self])
    rw [← Finsupp.linearCombination_apply, map_sub, Finsupp.linearCombination_single, one_smul,
      sub_eq_zero] at h0
    exact h0

/-- The claim `m4`. -/
theorem certificate :
    -- the criterion, for every field, all spaces and every spanning family, also an infinite one
    (∀ {K V Y ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
      (v : ι → V), Submodule.span K (Set.range v) = ⊤ → ∀ w : ι → Y,
      ((∃ T : V →ₗ[K] Y, ∀ i, T (v i) = w i) ↔
        ∀ c : ι →₀ K, (c.sum fun i a => a • v i) = 0 → (c.sum fun i a => a • w i) = 0)) ∧
    -- the example: the three vectors span `ℚ²`
    Submodule.span ℚ (Set.range ![((1 : ℚ), (0 : ℚ)), (0, 1), (1, 1)]) = ⊤ ∧
    -- no linear map has the values 2, 3, 6 at them
    (¬ ∃ T : ℚ × ℚ →ₗ[ℚ] ℚ, T (1, 0) = 2 ∧ T (0, 1) = 3 ∧ T (1, 1) = 6) ∧
    -- with the first two values 2 and 3 the third can be 5 and nothing else
    (∀ r : ℚ, (∃ T : ℚ × ℚ →ₗ[ℚ] ℚ, T (1, 0) = 2 ∧ T (0, 1) = 3 ∧ T (1, 1) = r) ↔ r = 5) := by
  have key : ∀ r : ℚ,
      (∃ T : ℚ × ℚ →ₗ[ℚ] ℚ, T (1, 0) = 2 ∧ T (0, 1) = 3 ∧ T (1, 1) = r) ↔ r = 5 := by
    intro r
    constructor
    · rintro ⟨T, h1, h2, h3⟩
      have h : ((1, 1) : ℚ × ℚ) = (1, 0) + (0, 1) := by simp
      rw [h, map_add, h1, h2] at h3
      rw [← h3]
      norm_num
    · rintro rfl
      refine ⟨(2 : ℚ) • LinearMap.fst ℚ ℚ ℚ + (3 : ℚ) • LinearMap.snd ℚ ℚ ℚ, ?_, ?_, ?_⟩ <;>
        norm_num
  refine ⟨fun v hv w => exists_iff v hv w, ?_, fun h => ?_, key⟩
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    have h : ((a, b) : ℚ × ℚ) = a • (1, 0) + b • (0, 1) := by simp
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · have := (key 6).1 h
    norm_num at this

end Arche.Developments.AnyValues.Claim4

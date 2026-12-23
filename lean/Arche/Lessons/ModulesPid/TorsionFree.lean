import Mathlib

open Module Submodule Set
namespace Arche.Lessons.ModulesPid.TorsionFree
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- mod.pid.torsion-free.proof. Clear all generator denominators simultaneously. -/
theorem finiteBasis [Module.Finite R M] [IsTorsionFree R M] :
    ∃ n, Nonempty (Basis (Fin n) R M) := by
  classical
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  -- Step 1. Maximal independence gives a relation with nonzero new coefficient.
  obtain ⟨I, hi, hmax⟩ := exists_maximal_linearIndepOn R v
  have multiple (i : Fin n) : ∃ a : R, a ≠ 0 ∧ a • v i ∈ span R (v '' I) := by
    by_cases h : i ∈ I
    · exact ⟨1, one_ne_zero, smul_mem _ _ (subset_span (mem_image_of_mem v h))⟩
    exact hmax i h
  choose a ha hmem using multiple
  -- Step 2. Multiply by the product and embed in the independent span.
  let A := ∏ i, a i
  have hn : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  let f := LinearMap.lsmul R M A
  have bound : span R (range v) ≤ (span R (v '' I)).comap f := by
    rw [span_le]
    rintro _ ⟨i, rfl⟩
    change (∏ j, a j) • v i ∈ span R (v '' I)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
    exact smul_mem _ _ (hmem i)
  rw [hv, image_eq_range] at bound
  have inside : LinearMap.range f ≤ span R (range (v ∘ (Subtype.val : I → Fin n))) := by
    rintro _ ⟨m, rfl⟩
    exact bound (show m ∈ (⊤ : Submodule R M) from mem_top)
  have inj : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_lsmul hn)
  obtain ⟨k, b⟩ := Submodule.basisOfPidOfLE inside (Basis.span hi)
  exact ⟨k, ⟨b.map (LinearEquiv.ofInjective f inj).symm⟩⟩
end Arche.Lessons.ModulesPid.TorsionFree

import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopFiltersFirstCountableALampForEveryNumber1.Finite
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem interpolate (Φ : Dual K (Dual K V)) {k : ℕ} (f : Fin k → Dual K V) :
    ∃ v : V, ∀ i, f i v = Φ (f i) := by
  let T : V →ₗ[K] (Fin k → K) := LinearMap.pi f
  obtain ⟨y, hy⟩ := (Module.evalEquiv K (Fin k → K)).surjective (Φ.comp T.dualMap)
  have he (g : Dual K (Fin k → K)) : g y = Φ (g.comp T) :=
    DFunLike.congr_fun hy g
  have hmem : y ∈ LinearMap.range T := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro g hg
    have hz : g.comp T = 0 := by
      ext v
      exact (Submodule.mem_dualAnnihilator g).mp hg _ ⟨v, rfl⟩
    rw [he, hz, map_zero]
  obtain ⟨v, rfl⟩ := hmem
  exact ⟨v, fun i => he (LinearMap.proj i)⟩
end Arche.Lessons.Astra.ClaimsDevTopFiltersFirstCountableALampForEveryNumber1.Finite

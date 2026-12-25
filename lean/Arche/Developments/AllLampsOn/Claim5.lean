import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false

namespace Arche.Developments.AllLampsOn.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.dual.transpose.all-lamps-on`, stated in the section
"What the dual map reaches". Mathlib writes `T.dualMap` for the dual map `T^*`.
-/

/-- The claim `m5`, for spaces of any dimension. -/
theorem certificate {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] (T : V →ₗ[K] Y) :
    -- the dual map sends `g` to `g ∘ T`
    (∀ g : Module.Dual K Y, T.dualMap g = g ∘ₗ T) ∧
    -- its image is the set of the functionals that vanish on the kernel of `T`
    Set.range T.dualMap = {f : Module.Dual K V | ∀ v, T v = 0 → f v = 0} ∧
    (Function.Surjective T.dualMap ↔ Function.Injective T) ∧
    (Function.Injective T.dualMap ↔ Function.Surjective T) ∧
    -- every functional on a subspace is a restriction
    (∀ (W : Submodule K V) (f : Module.Dual K W), ∃ g : Module.Dual K V, ∀ w : W, g w = f w) := by
  refine ⟨fun _ => rfl, ?_, LinearMap.dualMap_surjective_iff, LinearMap.dualMap_injective_iff,
    fun W f => ?_⟩
  · ext f
    have h := SetLike.ext_iff.1 (LinearMap.range_dualMap_eq_dualAnnihilator_ker T) f
    rw [LinearMap.mem_range, Submodule.mem_dualAnnihilator] at h
    exact h
  · obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    exact ⟨g, fun w => LinearMap.congr_fun hg w⟩

end Arche.Developments.AllLampsOn.Claim5

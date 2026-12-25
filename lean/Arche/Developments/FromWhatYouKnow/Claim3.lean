import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace Arche.Developments.FromWhatYouKnow.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.rank.factor.from-what-you-know`, stated in
the section "What can be reached".
-/

/-- The claim `m3`: if `R` is one linear plan for `S` through `T`, then the linear plans are exactly
the maps `R + N` with `N` linear and all values of `N` in the kernel of `T`. -/
theorem certificate {K V Y Z : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (T : V →ₗ[K] Y) (S : Z →ₗ[K] Y) (R : Z →ₗ[K] V) (h : S = T ∘ₗ R) (R' : Z →ₗ[K] V) :
    S = T ∘ₗ R' ↔ ∃ N : Z →ₗ[K] V, (∀ z, N z ∈ LinearMap.ker T) ∧ R' = R + N := by
  constructor
  · intro h'
    refine ⟨R' - R, fun z => ?_, by abel⟩
    have h1 : T (R z) = T (R' z) := LinearMap.congr_fun (h.symm.trans h') z
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, h1, sub_self]
  · rintro ⟨N, hN, rfl⟩
    ext z
    have h1 : T (N z) = 0 := hN z
    simp [h, h1]

end Arche.Developments.FromWhatYouKnow.Claim3

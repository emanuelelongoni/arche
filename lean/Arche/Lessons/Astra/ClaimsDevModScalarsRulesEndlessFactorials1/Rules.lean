import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Rules
open MeasureTheory Set Real Filter Topology
noncomputable section

universe u
variable {R : Type u} [Ring R]

def linear (r : R) := ∀ (M : Type u) [AddCommGroup M] [Module R M],
  ∃ f : M →ₗ[R] M, ∀ m, f m = r • m

theorem certificate (t : ∀ (M : Type u) [AddCommGroup M] [Module R M], M → M)
    (h : ∀ (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
      (f : M →ₗ[R] N) (m : M), f (t M m) = t N (f m)) :
    (∃! r : R, ∀ (M : Type u) [AddCommGroup M] [Module R M] (m : M), t M m = r • m) ∧
    (∀ r : R, linear r ↔ ∀ s, r*s = s*r) := by
  constructor
  · refine ⟨t R 1, ?_, ?_⟩
    · intro M _ _ m
      let f : R →ₗ[R] M := { toFun := fun a => a • m,
                              map_add' := fun a b => add_smul a b m,
                              map_smul' := fun a b => mul_smul a b m }
      have e := (h R M f 1).symm
      rw [show f 1 = m from one_smul _ _] at e
      exact e
    · intro r hr
      simpa [smul_eq_mul] using (hr R 1).symm
  · intro r
    constructor
    · intro hr s
      obtain ⟨f,hf⟩ := hr R
      simpa [hf,smul_eq_mul] using f.map_smul s (1:R)
    · intro hr M _ _
      refine ⟨{ toFun := fun m => r • m,
                map_add' := fun x y => smul_add r x y,
                map_smul' := ?_ },fun _ => rfl⟩
      intro s m
      change r • s • m = s • r • m
      rw [← mul_smul, ← mul_smul, hr]

end
end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Rules

import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Split
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem certificate {R A B C : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (he : Function.Exact f g) (hg : Function.Surjective g)
    (hs : (∃ s, g ∘ₗ s = LinearMap.id) ∨ (∃ r, r ∘ₗ f = LinearMap.id))
    (M : Type*) [AddCommGroup M] [Module R M] :
    (∀ u : M →ₗ[R] C, ∃ v : M →ₗ[R] B, g ∘ₗ v = u) ∧
    (∀ u : A →ₗ[R] M, ∃ w : B →ₗ[R] M, w ∘ₗ f = u) := by
  have iff := (he.split_tfae hf hg).out 1 2
  obtain ⟨s,hs'⟩ : ∃ s, g ∘ₗ s = LinearMap.id := hs.elim id iff.mpr
  obtain ⟨r,hr⟩ : ∃ r, r ∘ₗ f = LinearMap.id := iff.mp ⟨s,hs'⟩
  constructor
  · intro u
    exact ⟨s ∘ₗ u, by rw [← LinearMap.comp_assoc,hs', LinearMap.id_comp]⟩
  · intro u
    exact ⟨u ∘ₗ r, by rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]⟩

end
end Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle1.Split

import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsHelly1.Shared
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

lemma meet (s : Finset ι) (C : ι → Set E) {d : ℕ} (dim : Module.finrank ℝ E + 1 = d)
    (size : d ≤ s.card) (cv : ∀ i ∈ s, Convex ℝ (C i))
    (h : ∀ t ⊆ s, t.card = d → ∃ x, ∀ i ∈ t, x ∈ C i) :
    ∃ x, ∀ i ∈ s, x ∈ C i := by
  simp only [← dim] at size h
  simpa only [Set.Nonempty,Set.mem_iInter] using
    Convex.helly_theorem size cv (by simpa only [Set.Nonempty,Set.mem_iInter] using h)


end
end Arche.Lessons.Astra.ClaimsHelly1.Shared

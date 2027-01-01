import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesSheafNearEachPoint1.Germs

open Filter Topology Set

/-- Take X to be the interval with its subspace topology. Equality of germs
means agreement throughout some neighbourhood in X. -/
theorem certificate {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    IsOpen {x | f =ᶠ[𝓝 x] g} ∧
    {x | f =ᶠ[𝓝 x] g} = interior {x | f x = g x} ∧
    IsClosed {x | f x = g x} ∧
    ∀ a, f a ≠ g a → ∀ᶠ x in 𝓝 a, f x ≠ g x := by
  have eq : {x | f =ᶠ[𝓝 x] g} = interior {x | f x = g x} := by
    ext x
    exact mem_interior_iff_mem_nhds.symm
  have cl := isClosed_eq hf hg
  exact ⟨eq.symm ▸ isOpen_interior, eq, cl, fun _ h => cl.isOpen_compl.mem_nhds h⟩

end Arche.Lessons.Astra.ClaimsDevTopSheavesSheafNearEachPoint1.Germs

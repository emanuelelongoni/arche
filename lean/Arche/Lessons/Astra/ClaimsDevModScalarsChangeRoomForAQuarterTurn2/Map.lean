import Arche.Lessons.Next.N9Scalars.Change

namespace Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn2.Map
open Arche.Lessons.Next.N9Scalars.Change

-- Semilinearity along f is linearity when the target action is restricted along f.
theorem certificate {R S M N : Type*} [Ring R] [Ring S] (f : R →+* S)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (g : M →ₛₗ[f] N) :
    (∃! G : Extended f M →ₗ[S] N, ∀ m, G (el f 1 m) = g m) ∧
    (∀ G : Extended f M →ₗ[S] N, (∀ m, G (el f 1 m) = g m) →
      ∀ s m, G (el f s m) = s • g m) ∧
    (∀ (s : S) (r : R) (m : M), (s * f r) • g m = s • g (r • m)) := by
  refine ⟨extension g,?_,?_⟩
  · intro G h s m
    rw [el_eq,map_smul,h]
  · intro s r m
    rw [mul_smul,map_smulₛₗ]

end Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn2.Map

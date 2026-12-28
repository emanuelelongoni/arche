import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Sums
open scoped DirectSum

theorem certificate {R : Type*} [Ring R] {ι : Type*} (P : ι → Type*)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] :
    (Module.Projective R (⨁ i, P i) ↔ ∀ i, Module.Projective R (P i)) ∧
    (∀ J : Type*, Module.Projective (ZMod 6) (J → ZMod 6)) := by
  refine ⟨Module.Projective.directSum_iff, ?_⟩
  intro J
  let e : ZMod 6 ≃+* ZMod 2 × ZMod 3 := ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)
  let _ : IsSemisimpleRing (ZMod 6) := e.symm.isSemisimpleRing
  exact Module.projective_of_isSemisimpleRing _ _

end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Sums

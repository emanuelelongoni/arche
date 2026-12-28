import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Sums
open scoped DirectSum

theorem certificate {R : Type*} [Ring R] {ι : Type*} (P : ι → Type*)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] :
    (Module.Projective R (⨁ i, P i) ↔ ∀ i, Module.Projective R (P i)) ∧
    (∀ J : Type*, Module.Projective (ZMod 6) (J → ZMod 6)) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h i
    exact Module.Projective.of_split (DirectSum.lof R ι P i)
      (DirectSum.component R ι P i) (by simp)
  · intro h
    apply Module.Projective.of_lifting_property''
    intro f hf
    choose v hv using fun i =>
      Module.projective_lifting_property f (DirectSum.lof R ι P i) hf
    refine ⟨DirectSum.toModule R ι _ v, ?_⟩
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply]
    exact LinearMap.congr_fun (hv i) x
  intro J
  let e : ZMod 6 ≃+* ZMod 2 × ZMod 3 := ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)
  let _ : IsSemisimpleRing (ZMod 6) := e.symm.isSemisimpleRing
  exact Module.projective_of_isSemisimpleRing _ _

end Arche.Lessons.Astra.ClaimsDevModLostProjectiveOneMultiplication1.Sums

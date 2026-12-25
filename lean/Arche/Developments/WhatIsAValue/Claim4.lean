import Arche.Lessons.First.W6Points.Kernels
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false

namespace Arche.Developments.WhatIsAValue.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.points.first.what-is-a-value`, stated in "The field that belongs to a point" and the margin note of "The largest ideals".
-/

open Arche.Lessons.First.W6Points

/-- The claim `m4`. The field of fractions may be any field `K` in which `R/P` lies as in its field of fractions;
the last conjunct says that `FractionRing (R ⧸ P)` is one. -/
theorem certificate :
    (∀ P : Ideal ℤ, P.IsPrime → (P.IsMaximal ↔ P ≠ ⊥)) ∧
    ∀ (R : Type*) [CommRing R] (P : Ideal R), P.IsPrime →
      (∀ (K : Type*) [Field K] [Algebra (R ⧸ P) K] [IsFractionRing (R ⧸ P) K],
        RingHom.ker ((algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P)) = P) ∧
      IsField (FractionRing (R ⧸ P)) ∧ IsFractionRing (R ⧸ P) (FractionRing (R ⧸ P)) := by
  refine ⟨fun P hP => ⟨?_, fun h => hP.isMaximal h⟩, fun R _ P hP => ?_⟩
  · rintro h rfl
    exact Kernels.not_maximal h
  · have : IsDomain (R ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).2 hP
    refine ⟨fun K _ _ _ => ?_, Field.toIsField _, inferInstance⟩
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ P) K),
      Ideal.Quotient.eq_zero_iff_mem]

end Arche.Developments.WhatIsAValue.Claim4

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet1.ClosedPoint

/-- A closed set containing the point P contains every prime over P.
In any proposed decomposition into two closed sets, one contains P. -/
theorem closed {R : Type*} [CommRing R] (P : PrimeSpectrum R) :
    let Z := {Q : PrimeSpectrum R | P.asIdeal ≤ Q.asIdeal}
    IsClosed Z ∧ Z.Nonempty ∧ IsIrreducible Z ∧
      ¬ ∃ A B : Set (PrimeSpectrum R), IsClosed A ∧ IsClosed B ∧
        A ≠ Z ∧ B ≠ Z ∧ Z = A ∪ B := by
  intro Z
  have h : Z = closure ({P} : Set (PrimeSpectrum R)) :=
    (PrimeSpectrum.closure_singleton P).symm
  have hp : P ∈ Z := le_refl P.asIdeal
  have contains {A : Set (PrimeSpectrum R)} (hc : IsClosed A) (ha : P ∈ A) :
      Z ⊆ A := h ▸ closure_minimal (Set.singleton_subset_iff.mpr ha) hc
  refine ⟨by rw [h]; exact isClosed_closure, ⟨P,hp⟩,
    by rw [h]; exact isIrreducible_singleton.closure, ?_⟩
  rintro ⟨A,B,hA,hB,nA,nB,e⟩
  rw [e] at hp
  rcases hp with ha | hb
  · exact nA (Set.Subset.antisymm (by rw [e]; exact Set.subset_union_left) (contains hA ha))
  · exact nB (Set.Subset.antisymm (by rw [e]; exact Set.subset_union_right) (contains hB hb))

end Arche.Lessons.Astra.ClaimsDevRingSpecMinimalTwoThatMeet1.ClosedPoint

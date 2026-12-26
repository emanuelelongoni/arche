import Arche.Lessons.Next.N1Circle.Carlitz

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads2.Groups

open Arche.Lessons.Next.N1Circle.Carlitz

/-- Both groups of order four are excluded by the same strict inequality. -/
theorem whichGroups (R : Type*) [CommRing R] [IsDedekindDomain R]
    (h : ∀ g : Classes R, ∃ P : Ideal R, P.IsPrime ∧ P ≠ ⊥ ∧ cls P = g) :
    (∀ s t : Multiset R, (∀ x ∈ s, Irreducible x) → (∀ x ∈ t, Irreducible x) →
      Associated s.prod t.prod → s.card = t.card) ↔ ENat.card (Classes R) ≤ 2 := by
  refine ⟨fun H => le_of_not_gt fun hgt => ?_, (carlitz R).2.1⟩
  obtain ⟨s,t,hs,ht,e,ne⟩ := (carlitz R).2.2 hgt h
  exact ne (H s t hs ht (by rw [e]))

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads2.Groups

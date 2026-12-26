import Arche.Lessons.Undecidable.Listable

namespace Arche.Lessons.Astra.LogicProceduresComputation3.Opposite

open Arche.Lessons.Undecidable.Halting Arche.Lessons.Undecidable.Listable

/-- A reduction to K would list its complement as the domain of a partial computation. -/
private theorem impossible : ¬ ManyOneReducible (fun n => ¬ K n) K := by
  rintro ⟨f, hf, he⟩
  obtain ⟨g, hg, hd⟩ := domainIff.mp haltListed.1
  apply haltListed.2
  exact domainIff.mpr ⟨fun n => g (f n), hg.comp hf, fun n => (he n).trans (hd (f n))⟩

/-- The target must provide a yes answer if the source ever says yes, and
a no answer if the source ever says no. For decidable sources this suffices. -/
theorem certificate :
    (¬ ManyOneReducible K (fun n => ¬ K n)) ∧
    (¬ ManyOneReducible (fun n => ¬ K n) K) ∧
    ∀ S R : Set ℕ, ComputablePred (· ∈ S) →
      (ManyOneReducible (· ∈ S) (· ∈ R) ↔
        (S.Nonempty → R.Nonempty) ∧ (Sᶜ.Nonempty → Rᶜ.Nonempty)) := by
  classical
  refine ⟨?_, impossible, ?_⟩
  · rintro ⟨f, hf, he⟩
    exact impossible ⟨f, hf, fun n => by simpa using not_congr (he n)⟩
  intro S R hs
  constructor
  · rintro ⟨f, _, he⟩
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨f x, (he x).mp hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨f x, mt (he x).mpr hx⟩
  rintro ⟨yes, no⟩
  by_cases sy : S.Nonempty
  · obtain ⟨r, hr⟩ := yes sy
    by_cases sn : Sᶜ.Nonempty
    · obtain ⟨q, hq⟩ := no sn
      change q ∉ R at hq
      refine ⟨fun x => if x ∈ S then r else q,
        ComputablePred.ite (Computable.const r) (Computable.const q) hs, fun x => ?_⟩
      by_cases hx : x ∈ S <;> simp [hx, hr, hq]
    · exact ⟨_, Computable.const r, fun x => ⟨fun _ => hr,
        fun _ => Classical.byContradiction fun hx => sn ⟨x, hx⟩⟩⟩
  · obtain ⟨q, hq⟩ := no ⟨0, fun h => sy ⟨0, h⟩⟩
    exact ⟨_, Computable.const q, fun x => ⟨fun hx => (sy ⟨x, hx⟩).elim,
      fun h => (hq h).elim⟩⟩

end Arche.Lessons.Astra.LogicProceduresComputation3.Opposite

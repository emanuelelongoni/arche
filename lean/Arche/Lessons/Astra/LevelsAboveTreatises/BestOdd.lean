import Arche.Lessons.GeneralMatchings.Deficiency

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestOdd
open Arche.Lessons.GeneralMatchings.Shared Arche.Lessons.GeneralMatchings.Deficiency
variable {V : Type*} [Finite V] {G M : SimpleGraph V}

/-- Count odd components without a missed vertex by their distinct partners
in S and all other odd components by their missed vertices. -/
theorem bare (hM : IsMatching G M) (S : Set V) :
    (oddComp (G.induce Sᶜ) : ℤ) - S.ncard ≤ (missed M Set.univ).ncard := by
  rw [oddComp_induce]
  have := lower hM S
  omega

theorem attained (G : SimpleGraph V) :
    ∃ M, IsMaximum G M ∧ IsGreatest
      (Set.range fun S : Set V => (oddComp (G.induce Sᶜ) : ℤ) - S.ncard)
      ((missed M Set.univ).ncard : ℤ) := by
  obtain ⟨M,hM,_⟩ := exists_maximum G
  refine ⟨M,hM,?_⟩
  rw [(missed_deficiency hM).1]
  exact (tutte_berge G).1
end Arche.Lessons.Astra.LevelsAboveTreatises.BestOdd

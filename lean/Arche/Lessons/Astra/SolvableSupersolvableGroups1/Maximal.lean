import Mathlib
import Arche.Lessons.Solvable.MaximalSubgroupsOfSolvable

namespace Arche.Lessons.Astra.SolvableSupersolvableGroups1.Maximal

open Subgroup Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Solvable.SupersolvableChiefFactors Arche.Lessons.Solvable.SupersolvableClosure
open Arche.Lessons.Solvable.MaximalSubgroupsOfSolvable Arche.Lessons.Solvable.MinimalNormalElementaryAbelian

variable {G : Type*} [Group G] [Finite G]

theorem core (hG : IsSupersolvable G) (M : Subgroup G) (hM : IsCoatom M) : M.index.Prime := by
  obtain ⟨hmax, -⟩ := quotient_maximal hM M.normalCore_le
  have : Nontrivial (G ⧸ M.normalCore) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hmax.1 (Subsingleton.elim _ _)
  obtain ⟨L, hL⟩ := exists_minimalNormal (G ⧸ M.normalCore)
  rw [← (index_by_core G (isSolvable_of_isSupersolvable hG) M hM).2.1 L hL]
  exact (chief_factors_by_projection _).2
    (isSupersolvable_of_surjective hG (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)) L hL

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.Maximal

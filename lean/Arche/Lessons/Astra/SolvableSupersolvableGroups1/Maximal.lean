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

theorem firstTerm (hG : IsSupersolvable G) (M : Subgroup G) (hM : IsCoatom M) :
    M.index.Prime := by
  classical
  obtain ⟨S, hn, hf⟩ := prime_steps_of_cyclic hG
  have ex : ∃ i, tm S i ≤ M := ⟨S.length, by simp⟩
  have prev (i : ℕ) : i < Nat.find ex → ¬ tm S i ≤ M := Nat.find_min ex
  have last := Nat.find_spec ex
  have len := Nat.find_min' ex (show tm S S.length ≤ M by simp)
  cases e : Nat.find ex with
  | zero => rw [e,tm_zero] at last; exact (hM.1 (top_unique last)).elim
  | succ i =>
    rw [e] at prev last len
    have no := prev i i.lt_succ_self
    have join : M ⊔ tm S i = ⊤ := hM.2 _ (lt_of_le_not_ge le_sup_left (fun h => no (le_sup_right.trans h)))
    have := isNormal_iff.mp hn i
    have := isNormal_iff.mp hn (i+1)
    have hp := primeFactor_iff.mp (factorsHave_iff.mp hf i len)
    have div := relIndex_dvd_of_le_left (tm S i) last
    have eq := (Nat.dvd_prime hp).mp div |>.resolve_left (fun t => no (relIndex_eq_one.mp t))
    have product := index_inf (H := M) (K := tm S i)
    rw [inf_comm, index_inf, ← relIndex_sup_right M (tm S i), join, relIndex_top_right,
      eq,mul_comm] at product
    rwa [Nat.eq_of_mul_eq_mul_right (tm S i).index_pos product]

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.Maximal

import Mathlib

/-! Permutations and radical obstructions for *Five roots*. -/

namespace Arche.Lessons.Astra.TreatisesNew.Quintic

open Equiv Equiv.Perm
open scoped commutatorElement

/-- Each three-cycle results from dances on two triples that meet in one point. -/
theorem threeCycle (g : Perm (Fin 5)) (hg : g.IsThreeCycle) :
    ∃ a b : Perm (Fin 5), a.IsThreeCycle ∧ b.IsThreeCycle ∧ ⁅a, b⁆ = g := by
  let a : Perm (Fin 5) := swap 1 4 * swap 1 2
  let b : Perm (Fin 5) := swap 0 1 * swap 0 3
  have ha : a.IsThreeCycle := isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hb : b.IsThreeCycle := isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have he : ⁅a,b⁆ = swap 0 2 * swap 0 1 := by
    ext i
    fin_cases i <;> decide
  have hc : (⁅a,b⁆).IsThreeCycle := by
    rw [he]
    exact isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  obtain ⟨p, rfl⟩ := isConj_iff.mp (isConj_of_cycleType_eq (hc.cycleType.trans hg.cycleType.symm))
  refine ⟨p*a*p⁻¹, p*b*p⁻¹, ?_, ?_, ?_⟩
  · rw [IsThreeCycle, cycleType_conj, ha.cycleType]
  · rw [IsThreeCycle, cycleType_conj, hb.cycleType]
  · simp only [commutatorElement_def]
    group

/-- The three successive derived subgroups of S₄ inside S₄ itself. -/
theorem four :
    Subgroup.derivedSeries (Perm (Fin 4)) 1 = alternatingGroup (Fin 4) ∧
    Subgroup.derivedSeries (Perm (Fin 4)) 2 =
      (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype ∧
    Subgroup.derivedSeries (Perm (Fin 4)) 3 = ⊥ := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have h : commutator (Perm (Fin 4)) = alternatingGroup (Fin 4) := by
    apply le_antisymm alternatingGroup.commutator_perm_le
    rw [← closure_three_cycles_eq_alternating, Subgroup.closure_le, commutator_eq_closure]
    intro g hg
    apply Subgroup.subset_closure
    apply mem_commutatorSet_of_isConj_sq
    apply isConj_of_cycleType_eq
    rw [sq, IsThreeCycle.cycleType hg, IsThreeCycle.cycleType (IsThreeCycle.isThreeCycle_sq hg)]
  have h2 : Subgroup.derivedSeries (Perm (Fin 4)) 2 =
      (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype := by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one, h,
      ← Subgroup.map_subtype_commutator, alternatingGroup.kleinFour_eq_commutator h4]
  refine ⟨h, h2, ?_⟩
  have := alternatingGroup.kleinFour_isKleinFour h4
  have : IsMulCommutative (alternatingGroup.kleinFour (Fin 4)) := IsKleinFour.isMulCommutative
  rw [Subgroup.derivedSeries_succ, h2, ← Subgroup.map_commutator,
    ← Subgroup.map_subtype_commutator, commutator_eq_bot, Subgroup.map_bot, Subgroup.map_bot]

end Arche.Lessons.Astra.TreatisesNew.Quintic

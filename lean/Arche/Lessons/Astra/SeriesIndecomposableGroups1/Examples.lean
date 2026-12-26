import Arche.Lessons.GroupSeries.Defs
import Arche.Lessons.CertFour.PermSmall.NormalS4

namespace Arche.Lessons.Astra.SeriesIndecomposableGroups1.Examples

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.CertFour.PermSmall
open Equiv Equiv.Perm Subgroup

/-- A common nontrivial subgroup contradicts the trivial intersection of direct factors. -/
private theorem common {G : Type*} [Group G] (M : Subgroup G) (hm : M ≠ ⊥)
    (h : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → M ≤ N) : Indecomposable G := by
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hm
  refine ⟨⟨⟨x, 1, fun e => hx (Subtype.ext e)⟩⟩, ?_⟩
  rintro ⟨H, K, hH, hK, nH, nK, _, hi⟩
  exact hm (le_bot_iff.mp ((le_inf (h H nH hH) (h K nK hK)).trans hi.le))

/-- The intersection with the alternating group is normal. If trivial, sign
embeds N in the quotient of order two, so each conjugate of x in N equals x. -/
private theorem contains_alt {n : ℕ} (hn : 3 ≤ n)
    [IsSimpleGroup (alternatingGroup (Fin n))]
    (N : Subgroup (Perm (Fin n))) (normal : N.Normal) (ne : N ≠ ⊥) :
    alternatingGroup (Fin n) ≤ N := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.subgroupOf (alternatingGroup (Fin n)))
    with h | h
  · have disj := Subgroup.subgroupOf_eq_bot.mp h
    have central : N ≤ center (Perm (Fin n)) := by
      intro x hx
      apply Subgroup.mem_center_iff.mpr
      intro g
      have he : g * x * g⁻¹ * x⁻¹ = 1 := by
        apply Subgroup.disjoint_def.mp disj (N.mul_mem (normal.conj_mem x hx g) (N.inv_mem hx))
        rw [mem_alternatingGroup, map_mul, map_mul, map_mul, map_inv, map_inv]
        rw [mul_comm (sign g), mul_assoc (sign x), mul_inv_cancel, mul_one, mul_inv_cancel]
      exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he)
    rw [Arche.Lessons.Permutations.Conjugacy.conjCentreFinByRedirecting n hn] at central
    exact (ne (le_bot_iff.mp central)).elim
  · exact Subgroup.subgroupOf_eq_top.mp h

private theorem symmetric (n : ℕ) (hn : 3 ≤ n) : Indecomposable (Perm (Fin n)) := by
  by_cases h4 : n = 4
  · subst n
    apply common Shared.V NormalS4.chainS.1.ne'
    intro N normal ne
    rcases NormalS4.sumsS N normal with h | h | h | h
    · contradiction
    · exact h.ge
    · exact h.symm ▸ NormalS4.chainS.2.1.le
    · exact h.symm ▸ le_top
  haveI : IsSimpleGroup (alternatingGroup (Fin n)) := by
    by_cases h3 : n = 3
    · subst n
      apply isSimpleGroup_of_prime_card (p := 3)
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide
    · exact alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)
  exact common _ ((alternatingGroup (Fin n)).nontrivial_iff_ne_bot.mp inferInstance)
    (contains_alt hn)

private theorem alternatingFour : Indecomposable (alternatingGroup (Fin 4)) := by
  apply common Shared.VA NormalS4.chainA.1.ne'
  intro N normal ne
  rcases NormalS4.sumsA N normal with h | h | h
  · contradiction
  · exact h.ge
  · exact h.symm ▸ le_top

/-- In Q₈ every element besides 1 and the central involution squares to it. -/
private theorem quaternion : Indecomposable (QuaternionGroup 2) := by
  let z : QuaternionGroup 2 := QuaternionGroup.a 2
  apply common (zpowers z)
  · intro h
    have hz : z ∈ zpowers z := mem_zpowers z
    rw [h, mem_bot] at hz
    exact (by unfold z; decide : z ≠ 1) hz
  intro N _ ne
  apply zpowers_le.mpr
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ne
  have casesQ (y : QuaternionGroup 2) : y = 1 ∨ y = z ∨ y ^ 2 = z := by
    rcases y with (i | i) <;> change Fin 4 at i <;> fin_cases i <;> unfold z <;> decide
  rcases casesQ x with e | e | e
  · exact (hx (Subtype.ext e)).elim
  · exact e ▸ x.property
  · exact e ▸ N.pow_mem x.property 2

/-- grp.series.symmetric-quaternion-and-a4-indecomposable -/
theorem certificate :
    (∀ n : ℕ, 3 ≤ n → Indecomposable (Perm (Fin n))) ∧
    Indecomposable (QuaternionGroup 2) ∧ Indecomposable (alternatingGroup (Fin 4)) :=
  ⟨symmetric, quaternion, alternatingFour⟩

end Arche.Lessons.Astra.SeriesIndecomposableGroups1.Examples

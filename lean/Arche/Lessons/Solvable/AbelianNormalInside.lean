import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic

/-!
# An abelian normal subgroup inside a normal subgroup

`grp.solvable.abelian-normal-subgroup-inside-normal`, by the last non-trivial term of the derived
series of `N`, and `grp.solvable.abelian-normal-subgroup-from-ambient-derived-series`, by the last
non-trivial intersection of `N` with the derived series of `G`.
-/

namespace Arche.Lessons.Solvable.AbelianNormalInside

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The claim for a solvable normal subgroup of an arbitrary group. The derived length `d` of `N` is
the least index with `N^(d) = 1`, and `A = N^(d-1)`. -/
lemma of_solvable_normal (N : Subgroup G) (hN : N.Normal) (hs : Group.IsSolvable N) (h1 : N ≠ ⊥) :
    ∃ A : Subgroup G, A ≤ N ∧ A ≠ ⊥ ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A.Normal ∧
      (A.subgroupOf N).Characteristic := by
  classical
  have hex : ∃ n, Subgroup.derivedSeries N n = ⊥ := hs.solvable
  -- `d ≥ 1`, because only the trivial group has derived length `0`
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => h1 ?_
    have h : Subgroup.derivedSeries N 0 = ⊥ := h0 ▸ Nat.find_spec hex
    rw [Subgroup.derivedSeries_zero] at h
    have := congrArg (Subgroup.map N.subtype) h
    simpa [← MonoidHom.range_eq_map] using this
  have hne : Subgroup.derivedSeries N k ≠ ⊥ := Nat.find_min hex (hk ▸ Nat.lt_succ_self k)
  have hbot : ⁅Subgroup.derivedSeries N k, Subgroup.derivedSeries N k⁆ = ⊥ := by
    rw [← Subgroup.derivedSeries_succ, ← hk]
    exact Nat.find_spec hex
  have hchar : (Subgroup.derivedSeries N k).Characteristic := inferInstance
  refine ⟨(Subgroup.derivedSeries N k).map N.subtype, map_subtype_le _, ?_, ?_, inferInstance, ?_⟩
  · rwa [Ne, map_eq_bot_iff_of_injective _ N.subtype_injective]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h := commutator_mem_commutator ha hb
    rw [hbot, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
    exact congrArg Subtype.val h
  · rwa [subgroupOf, comap_map_eq_self_of_injective N.subtype_injective]

/-- `grp.solvable.abelian-normal-subgroup-inside-normal.proof-last-term-of-the-derived-series-of-n`:
the theorem for a solvable group `G`, and its extension to a solvable normal subgroup of any
group. -/
theorem abelian_normal_inside (G : Type*) [Group G] :
    (Group.IsSolvable G → ∀ N : Subgroup G, N.Normal → N ≠ ⊥ →
      ∃ A : Subgroup G, A ≤ N ∧ A ≠ ⊥ ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A.Normal ∧
        (A.subgroupOf N).Characteristic) ∧
    (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N ≠ ⊥ →
      ∃ A : Subgroup G, A ≤ N ∧ A ≠ ⊥ ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ A.Normal ∧
        (A.subgroupOf N).Characteristic) :=
  ⟨fun _ N hN h1 => of_solvable_normal N hN inferInstance h1,
    fun N hN hs h1 => of_solvable_normal N hN hs h1⟩

/-- `grp.solvable.abelian-normal-subgroup-inside-normal.proof-intersect-with-the-derived-series-of-g`,
a proof of `grp.solvable.abelian-normal-subgroup-from-ambient-derived-series`: there is a largest
index `i` with `N ∩ G^(i) ≠ 1`, and for the largest index the intersection is a non-trivial abelian
normal subgroup of `G` inside `N`. -/
theorem abelian_normal_from_ambient (hG : Group.IsSolvable G) (N : Subgroup G) (hN : N.Normal)
    (h1 : N ≠ ⊥) :
    (∃ i, IsGreatest {i | N ⊓ Subgroup.derivedSeries G i ≠ ⊥} i) ∧
    ∀ i, IsGreatest {i | N ⊓ Subgroup.derivedSeries G i ≠ ⊥} i →
      N ⊓ Subgroup.derivedSeries G i ≠ ⊥ ∧ N ⊓ Subgroup.derivedSeries G i ≤ N ∧
      (∀ a ∈ N ⊓ Subgroup.derivedSeries G i, ∀ b ∈ N ⊓ Subgroup.derivedSeries G i,
        a * b = b * a) ∧
      (N ⊓ Subgroup.derivedSeries G i).Normal := by
  constructor
  · -- `N_0 = N ≠ 1` and `N_m = 1`, so the set of indices is not empty and bounded by `m`
    obtain ⟨m, hm⟩ := hG.solvable
    have hne : {i | N ⊓ Subgroup.derivedSeries G i ≠ ⊥}.Nonempty :=
      ⟨0, by simpa [Subgroup.derivedSeries_zero] using h1⟩
    have hbdd : BddAbove {i | N ⊓ Subgroup.derivedSeries G i ≠ ⊥} := by
      refine ⟨m, fun i hi => le_of_not_gt fun hlt => hi ?_⟩
      have : Subgroup.derivedSeries G i ≤ ⊥ := hm ▸ Subgroup.derivedSeries_antitone G hlt.le
      rw [le_bot_iff.mp this, inf_bot_eq]
    exact ⟨_, Nat.sSup_mem hne hbdd, fun i hi => le_csSup hbdd hi⟩
  · rintro i ⟨hi, hmax⟩
    refine ⟨hi, inf_le_left, ?_, inferInstance⟩
    have hnext : N ⊓ Subgroup.derivedSeries G (i + 1) = ⊥ := by
      by_contra h
      exact absurd (hmax h) (by simp)
    rintro a ⟨haN, hai⟩ b ⟨hbN, hbi⟩
    have hmem : ⁅a, b⁆ ∈ N ⊓ Subgroup.derivedSeries G (i + 1) := by
      refine ⟨?_, ?_⟩
      · rw [commutatorElement_def]
        exact N.mul_mem (N.mul_mem (N.mul_mem haN hbN) (N.inv_mem haN)) (N.inv_mem hbN)
      · rw [Subgroup.derivedSeries_succ]
        exact commutator_mem_commutator hai hbi
    rw [hnext, mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    exact hmem

end Arche.Lessons.Solvable.AbelianNormalInside

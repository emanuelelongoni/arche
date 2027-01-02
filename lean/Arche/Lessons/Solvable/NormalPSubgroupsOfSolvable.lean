import Arche.Lessons.Solvable.ClosureByAbelianSeries
import Arche.Lessons.Solvable.MinimalNormalElementaryAbelian

/-!
# Normal `p`-subgroups and abelian characteristic subgroups of solvable groups

`grp.solvable.nontrivial-normal-p-subgroup`, by a smallest normal subgroup and the last non-trivial
term of the derived series.
-/

namespace Arche.Lessons.Solvable.NormalPSubgroupsOfSolvable

open Subgroup Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.Solvable.AbelianMinimalNormal
open Arche.Lessons.Solvable.MinimalNormalElementaryAbelian
open Arche.Lessons.Solvable.ClosureByAbelianSeries (derivedLength)
open scoped commutatorElement

universe u

/-- The elements with `x ^ p = 1` of an abelian characteristic subgroup `A` of `G` form a
characteristic subgroup of `G`: an automorphism of `G` restricts to one of `A`. -/
theorem torsion_map_characteristic {G : Type u} [Group G] (p : ℕ) {A : Subgroup G}
    (hA : A.Characteristic) (hab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    ((torsion p A hab).map A.subtype).Characteristic := by
  refine characteristic_iff_map_le.2 fun α => ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hx' : (x : G) ^ p = 1 := congrArg Subtype.val (show x ^ p = 1 from hx)
  have hα : α x ∈ A := characteristic_iff_map_le.1 hA α ⟨x, x.2, rfl⟩
  refine ⟨⟨α x, hα⟩, Subtype.ext ?_, rfl⟩
  change α (x : G) ^ p = 1
  rw [← map_pow, hx', map_one]

/-- `grp.solvable.nontrivial-normal-p-subgroup.proof-smallest-normal-subgroup-and-last-derived-term`,
all three parts. `ElementaryAbelian p N` contains that `N` is a `p`-group. -/
theorem smallest_normal_and_last_derived_term (G : Type u) [Group G] [Finite G] [Nontrivial G]
    (hG : Group.IsSolvable G) :
    -- Part 1
    ((∃ p, p.Prime ∧ ∃ P : Subgroup G, P.Normal ∧ P ≠ ⊥ ∧ IsPGroup p P) ∧
      ∀ N : Subgroup G, MinimalNormal N →
        ∃ p, p.Prime ∧ N.Normal ∧ N ≠ ⊥ ∧ IsPGroup p N ∧ ElementaryAbelian p N) ∧
    -- Part 2
    (1 ≤ derivedLength G ∧ Subgroup.derivedSeries G (derivedLength G - 1) ≠ ⊥ ∧
      (∀ a ∈ Subgroup.derivedSeries G (derivedLength G - 1),
        ∀ b ∈ Subgroup.derivedSeries G (derivedLength G - 1), a * b = b * a) ∧
      (Subgroup.derivedSeries G (derivedLength G - 1)).Characteristic) ∧
    -- Part 3
    ∃ p, p.Prime ∧ ∃ E : Subgroup G, E ≠ ⊥ ∧ E.Characteristic ∧ ElementaryAbelian p E := by
  have every : ∀ N : Subgroup G, MinimalNormal N →
      ∃ p, p.Prime ∧ N.Normal ∧ N ≠ ⊥ ∧ IsPGroup p N ∧ ElementaryAbelian p N := fun N hN =>
    let ⟨p, hp, h⟩ := (elementary_by_derived_subgroup G).1 ‹_› hG N hN
    ⟨p, hp, hN.1, hN.2.1, h.2.2.2.1, h⟩
  have two : 1 ≤ derivedLength G ∧ Subgroup.derivedSeries G (derivedLength G - 1) ≠ ⊥ ∧
      (∀ a ∈ Subgroup.derivedSeries G (derivedLength G - 1),
        ∀ b ∈ Subgroup.derivedSeries G (derivedLength G - 1), a * b = b * a) ∧
      (Subgroup.derivedSeries G (derivedLength G - 1)).Characteristic := by
    have hn : Subgroup.derivedSeries G (derivedLength G) = ⊥ :=
      Nat.sInf_mem (s := {n | Subgroup.derivedSeries G n = ⊥}) hG.solvable
    have h1 : 1 ≤ derivedLength G := Nat.one_le_iff_ne_zero.2 fun h0 => by
      rw [h0, Subgroup.derivedSeries_zero] at hn
      exact top_ne_bot hn
    refine ⟨h1, fun h => ?_, fun a ha b hb => ?_, inferInstance⟩
    · have : derivedLength G ≤ derivedLength G - 1 :=
        Nat.sInf_le (s := {n | Subgroup.derivedSeries G n = ⊥}) h
      omega
    · have h : ⁅a, b⁆ ∈ Subgroup.derivedSeries G (derivedLength G - 1 + 1) := by
        rw [Subgroup.derivedSeries_succ]
        exact commutator_mem_commutator ha hb
      rw [Nat.sub_add_cancel h1, hn, mem_bot] at h
      exact commutatorElement_eq_one_iff_mul_comm.1 h
  refine ⟨⟨?_, every⟩, two, ?_⟩
  · -- a non-trivial normal subgroup of least order
    obtain ⟨N, hN⟩ := exists_minimalNormal G
    obtain ⟨p, hp, h1, h2, h3, -⟩ := every N hN
    exact ⟨p, hp, N, h1, h2, h3⟩
  · obtain ⟨-, hne, hab, hchar⟩ := two
    generalize Subgroup.derivedSeries G (derivedLength G - 1) = A at hne hab hchar
    obtain ⟨p, hp, b, hbA, hbp, hb1⟩ := exists_prime_order A hne
    have hE : (torsion p A hab).map A.subtype ≠ ⊥ := fun h => by
      have hb : b ∈ (torsion p A hab).map A.subtype := ⟨⟨b, hbA⟩, Subtype.ext hbp, rfl⟩
      rw [h] at hb
      exact hb1 (mem_bot.1 hb)
    have hab' : ∀ x ∈ (torsion p A hab).map A.subtype, ∀ y ∈ (torsion p A hab).map A.subtype,
        x * y = y * x := fun x hx y hy => hab x (map_subtype_le _ hx) y (map_subtype_le _ hy)
    refine ⟨p, hp, _, hE, torsion_map_characteristic p hchar hab, hab',
      elementary_of_pow_eq_one hp _ hE hab' ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Subtype.val (show x ^ p = 1 from hx)

end Arche.Lessons.Solvable.NormalPSubgroupsOfSolvable

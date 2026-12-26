import Arche.Lessons.Nilpotent.UpperAndLowerSeries
import Arche.Lessons.Solvable.ClosureByAbelianSeries
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic

/-!
# Nilpotent groups are solvable

`gamma G i` is the lower central series numbered from `γ_1 = G`; the derived series starts at
`G^(0) = G`. `CentralSeries G n S` says `1 = S 0 ≤ ⋯ ≤ S n = G` with `[S (i+1), G] ≤ S i`.
-/

namespace Arche.Lessons.Nilpotent.NilpotentImpliesSolvable

open Subgroup ClosureOfNilpotency CommutatorsOfSeriesTerms CommutatorSubgroupBasics
  UpperAndLowerSeries
open Arche.Lessons.Solvable.ClosureByAbelianSeries (derivedLength)

variable {G : Type*} [Group G]

/-- What `G^(c) = 1` says about solvability and derived length. -/
theorem solvable_of_derived_eq_bot {c : ℕ} (h : Subgroup.derivedSeries G c = ⊥) :
    Group.IsSolvable G ∧ derivedLength G ≤ c :=
  ⟨⟨c, h⟩, Nat.sInf_le h⟩

/-- Down a central series of length `c`: `G^(k) ≤ G_{c-k}`, since `[G_{i+1}, G_{i+1}] ≤ G_i`. -/
theorem derived_le_centralSeries {c : ℕ} {S : ℕ → Subgroup G} (h : CentralSeries G c S) :
    ∀ k ≤ c, Subgroup.derivedSeries G k ≤ S (c - k) := by
  have factor (i : ℕ) (hi : i < c) : ⁅S (i + 1), S (i + 1)⁆ ≤ S i :=
    (mono le_rfl le_top).trans (h.central i hi)
  intro k hk
  induction k with
  | zero => rw [Nat.sub_zero, h.top]; exact le_top
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ]
    refine (mono (ih (by omega)) (ih (by omega))).trans ?_
    have := factor (c - (k + 1)) (by omega)
    rwa [show c - (k + 1) + 1 = c - k by omega] at this

theorem derived_eq_bot_of_centralSeries {c : ℕ} {S : ℕ → Subgroup G} (h : CentralSeries G c S) :
    Subgroup.derivedSeries G c = ⊥ := by
  have := derived_le_centralSeries h c le_rfl
  rwa [Nat.sub_self, h.bottom, le_bot_iff] at this

/-- Certifies `grp.nilpotent.nilpotent-implies-solvable.proof-central-factors-are-abelian`. -/
theorem central_factors_are_abelian (G : Type*) [Group G] :
    (∀ i, Subgroup.derivedSeries G i ≤ gamma G (i + 1)) ∧
    (Group.IsNilpotent G → Subgroup.derivedSeries G (Group.nilpotencyClass G) = ⊥ ∧
      Group.IsSolvable G ∧ derivedLength G ≤ Group.nilpotencyClass G) := by
  constructor
  · intro i
    -- the quotient `Q = G/γ_{i+1}` has a central series of length `i`
    let π := QuotientGroup.mk' (gamma G (i + 1))
    have last : gamma (G ⧸ gamma G (i + 1)) (i + 1) = ⊥ := by
      rw [← map_gamma, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have hQ := derived_eq_bot_of_centralSeries (lower_centralSeries last)
    -- and `π` carries the derived series onto the derived series
    have image (k : ℕ) : (Subgroup.derivedSeries G k).map π =
        Subgroup.derivedSeries (G ⧸ gamma G (i + 1)) k := by
      induction k with
      | zero => exact map_top_of_surjective π (QuotientGroup.mk'_surjective _)
      | succ k ih =>
        rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ,
          CommutatorSubgroupBasics.map_commutator, ih]
    rw [← image, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hQ
    exact hQ
  · intro _
    obtain ⟨S, hS⟩ := exists_centralSeries G
    have := derived_eq_bot_of_centralSeries hS
    exact ⟨this, solvable_of_derived_eq_bot this⟩

/-- Certifies `grp.nilpotent.nilpotent-implies-solvable.proof-compare-derived-and-lower-series`. -/
theorem compare_derived_and_lower_series (G : Type*) [Group G] :
    (∀ i, Subgroup.derivedSeries G i ≤ gamma G (i + 1)) ∧
    (Group.IsNilpotent G → Subgroup.derivedSeries G (Group.nilpotencyClass G) = ⊥ ∧
      Group.IsSolvable G ∧ derivedLength G ≤ Group.nilpotencyClass G) := by
  have compare (i : ℕ) : Subgroup.derivedSeries G i ≤ gamma G (i + 1) := by
    induction i with
    | zero => exact le_top
    | succ i ih =>
      rw [Subgroup.derivedSeries_succ, gamma_succ (by omega)]
      exact mono ih le_top
  refine ⟨compare, fun _ => ?_⟩
  have last : gamma G (Group.nilpotencyClass G + 1) = ⊥ := lowerCentralSeries_nilpotencyClass
  have : Subgroup.derivedSeries G (Group.nilpotencyClass G) = ⊥ :=
    le_bot_iff.1 ((compare _).trans last.le)
  exact ⟨this, solvable_of_derived_eq_bot this⟩

end Arche.Lessons.Nilpotent.NilpotentImpliesSolvable

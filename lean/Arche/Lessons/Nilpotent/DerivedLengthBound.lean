import Arche.Lessons.Nilpotent.CommutatorsOfSeriesTerms
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic

/-!
# The derived series falls at least as fast as the indices `2 ^ k`

The lower central series `gamma G i` is numbered from `1`, as in the prose.
-/

namespace Arche.Lessons.Nilpotent.DerivedLengthBound

open Subgroup CommutatorSubgroupBasics CommutatorsOfSeriesTerms

variable {G : Type*} [Group G]

/-- `G^(k) ≤ γ_{2^k}`, by induction on `k`: each step doubles the index. -/
theorem derivedSeries_le_gamma (k : ℕ) : Subgroup.derivedSeries G k ≤ gamma G (2 ^ k) := by
  induction k with
  | zero => exact le_top
  | succ k ih =>
    calc Subgroup.derivedSeries G (k + 1) = ⁅Subgroup.derivedSeries G k, Subgroup.derivedSeries G k⁆ := Subgroup.derivedSeries_succ G k
      _ ≤ ⁅gamma G (2 ^ k), gamma G (2 ^ k)⁆ := mono ih ih
      _ ≤ gamma G (2 ^ k + 2 ^ k) :=
        inductWithThreeSubgroups G _ _ Nat.one_le_two_pow Nat.one_le_two_pow
      _ = gamma G (2 ^ (k + 1)) := by rw [pow_succ, mul_two]

theorem gamma_antitone {i j : ℕ} (h : i ≤ j) : gamma G j ≤ gamma G i :=
  lowerCentralSeries_antitone _ (Nat.sub_le_sub_right h 1)

/-- If the class is at most `c` and `c < 2 ^ k`, then `G^(k) = 1`. -/
theorem derivedSeries_eq_bot [Group.IsNilpotent G] {c k : ℕ} (hc : Group.nilpotencyClass G ≤ c)
    (hk : c < 2 ^ k) : Subgroup.derivedSeries G k = ⊥ := by
  have last : gamma G (c + 1) = ⊥ := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 hc
  exact le_bot_iff.1 ((derivedSeries_le_gamma k).trans ((gamma_antitone hk).trans last.le))

/-- Certifies `grp.nilpotent.derived-length-bound.proof-square-the-index`. "Derived length at most
`k`" is `Subgroup.derivedSeries G k = ⊥`, and `Nat.log 2 c` is the integral part of `log₂ c`. -/
theorem square_the_index (G : Type*) [Group G] :
    (∀ k : ℕ, Subgroup.derivedSeries G k ≤ gamma G (2 ^ k)) ∧
    (∀ c : ℕ, 1 ≤ c → Group.IsNilpotent G → Group.nilpotencyClass G = c →
      Group.IsSolvable G ∧ Subgroup.derivedSeries G (Nat.log 2 c + 1) = ⊥ ∧
      (c = 1 → Subgroup.derivedSeries G 1 = ⊥) ∧
      (c = 2 ∨ c = 3 → Subgroup.derivedSeries G 2 = ⊥) ∧
      (4 ≤ c ∧ c ≤ 7 → Subgroup.derivedSeries G 3 = ⊥) ∧
      (8 ≤ c ∧ c ≤ 15 → Subgroup.derivedSeries G 4 = ⊥)) ∧
    Subgroup.derivedSeries G 2 ≤ gamma G 4 ∧
    (Group.IsNilpotent G → Group.nilpotencyClass G ≤ 3 →
      ∀ x ∈ commutator G, ∀ y ∈ commutator G, x * y = y * x) := by
  refine ⟨derivedSeries_le_gamma, fun c _ _ hc => ?_, derivedSeries_le_gamma 2, fun _ hc => ?_⟩
  · have bound : Subgroup.derivedSeries G (Nat.log 2 c + 1) = ⊥ :=
      derivedSeries_eq_bot hc.le (Nat.lt_pow_succ_log_self one_lt_two c)
    refine ⟨⟨_, bound⟩, bound, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      exact derivedSeries_eq_bot hc.le (by omega)
  · have h : ⁅commutator G, commutator G⁆ = ⊥ := by
      rw [← Subgroup.derivedSeries_one, ← Subgroup.derivedSeries_succ]
      exact derivedSeries_eq_bot hc (by norm_num)
    exact (eq_bot_iff_commute _ _).1 h

end Arche.Lessons.Nilpotent.DerivedLengthBound

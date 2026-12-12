import Mathlib

namespace Arche.Lessons.Cosets.Statements.OrderInQuotient

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.order-in-quotient. -/
theorem orderInQuotient (N : Subgroup G) [N.Normal] (g : G) :
    let q : G ⧸ N := g
    (∀ m : ℤ, q ^ m = 1 ↔ g ^ m ∈ N) ∧
    (∀ k : ℕ, 0 < k → (orderOf q = k ↔
      g ^ k ∈ N ∧ ∀ j : ℕ, j < k → 0 < j → g ^ j ∉ N)) ∧
    (¬ IsOfFinOrder q ↔ ¬ ∃ k : ℕ, 0 < k ∧ g ^ k ∈ N) ∧
    (IsOfFinOrder q → ∀ m : ℤ, g ^ m ∈ N ↔ (orderOf q : ℤ) ∣ m) ∧
    (IsOfFinOrder g → IsOfFinOrder q ∧ orderOf q ∣ orderOf g) ∧
    (Finite (G ⧸ N) → orderOf q ∣ N.index ∧ g ^ N.index ∈ N) := by
  intro q
  have intPower (m : ℤ) : q ^ m = 1 ↔ g ^ m ∈ N := by
    rw [show q = (g : G ⧸ N) from rfl, ← QuotientGroup.mk_zpow]
    exact QuotientGroup.eq_one_iff _
  have natPower (m : ℕ) : q ^ m = 1 ↔ g ^ m ∈ N := by
    simpa only [zpow_natCast] using intPower (m : ℤ)
  have dvd : orderOf q ∣ orderOf g := orderOf_map_dvd (QuotientGroup.mk' N) g
  refine ⟨intPower, ?_, ?_, fun _ m => (intPower m).symm.trans orderOf_dvd_iff_zpow_eq_one.symm,
    fun h => ⟨orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos dvd (orderOf_pos_iff.mpr h)), dvd⟩, ?_⟩
  · intro k hk
    rw [orderOf_eq_iff hk, natPower]
    exact and_congr_right fun _ => forall_congr' fun j =>
      forall_congr' fun _ => forall_congr' fun _ => not_congr (natPower j)
  · simp only [isOfFinOrder_iff_pow_eq_one, natPower]
  · intro finite
    let := finite
    have h : orderOf q ∣ N.index := orderOf_dvd_natCard q
    exact ⟨h, (natPower _).mp (orderOf_dvd_iff_pow_eq_one.mp h)⟩

end Arche.Lessons.Cosets.Statements.OrderInQuotient

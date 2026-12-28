import Arche.Lessons.Next.N2Pieces.CubeGroup
import Mathlib.GroupTheory.Perm.Fin

namespace Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.CubeOrders

open Arche.Lessons.Next.N2Pieces.CubeGroup

private theorem eleven : ∃ a : B, orderOf a = 11 ∧ a.τ.cycleType = {11} := by
  let t := Fin.cycleRange (10 : Fin 12)
  have ht : t.cycleType = {11} := by
    unfold t
    rw [Fin.cycleType_cycleRange (by decide : (10 : Fin 12) ≠ 0)]
    rfl
  have hs : Equiv.Perm.sign t = 1 := by
    unfold t
    rw [Fin.sign_cycleRange]
    decide
  have ho : orderOf t = 11 := by
    rw [← Equiv.Perm.lcm_cycleType, ht]
    simp
  let a : B := ⟨0, 0, 1, t, by simp, by simp, by rw [map_one, hs]⟩
  have hp (k : ℕ) : (a ^ k).x = 0 ∧ (a ^ k).y = 0 ∧
      (a ^ k).σ = 1 ∧ (a ^ k).τ = t ^ k := by
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact ⟨rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_x, mul_y, mul_σ, mul_τ, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
      exact ⟨zero_add _, zero_add _, one_mul _, rfl⟩
  refine ⟨a, ?_, ht⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply orderOf_eq_prime
  · obtain ⟨hx, hy, hσ, hτ⟩ := hp 11
    exact B.ext hx hy hσ (hτ.trans (ho ▸ pow_orderOf_eq_one t : t ^ 11 = 1))
  · intro h
    have e : t = 1 := congrArg B.τ h
    rw [e, orderOf_one] at ho
    contradiction

theorem orders :
    Nat.card B = 43252003274489856000 ∧
    Nat.card B = 2^27 * 3^14 * 5^3 * 7^2 * 11 ∧
    (∃ a : B, orderOf a = 11 ∧ a.τ.cycleType = {11}) ∧
    (∃ a : B, orderOf a = 7) ∧
    (∃ a : B, orderOf a = 5) ∧
    ¬ ∃ a : B, orderOf a = 13 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by rw [card_B]; decide, by rw [card_B]; decide, eleven,
    exists_prime_orderOf_dvd_card' 7 (by rw [card_B]; decide),
    exists_prime_orderOf_dvd_card' 5 (by rw [card_B]; decide), ?_⟩
  rintro ⟨a, ha⟩
  have h := orderOf_dvd_natCard a
  rw [ha, card_B] at h
  exact (by decide : ¬ (13 ∣ 3 ^ 7 * 2 ^ 11 * (Nat.factorial 8 * Nat.factorial 12 / 2))) h

end Arche.Lessons.Astra.ClaimsGrpActionsCauchy2.CubeOrders

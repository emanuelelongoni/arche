import Mathlib.GroupTheory.IndexNormal

namespace Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check09
variable {G : Type*} [Group G] (H : Subgroup G)

lemma factorialBound [H.FiniteIndex] :
    H.normalCore.relIndex H ∣ (H.index - 1).factorial := by
  have h := H.index_normalCore_dvd_factorial_index
  rw [← Subgroup.relIndex_mul_index H.normalCore_le,
    ← Nat.mul_factorial_pred H.index_pos.ne', mul_comm _ H.index] at h
  exact Nat.dvd_of_mul_dvd_mul_left H.index_pos h

def row (g h n d : ℕ) : Prop :=
  g / h = n ∧ Nat.gcd (n - 1).factorial h = d

theorem certificate [Finite H] [H.FiniteIndex] :
    (row 99 11 9 1 ∧ row 75 25 3 1 ∧ row 36 9 4 3 ∧ row 30 6 5 6 ∧ row 175 25 7 5) ∧
    H.index = Nat.card G / Nat.card H ∧
    H.normalCore.relIndex H ∣ Nat.gcd (H.index - 1).factorial (Nat.card H) ∧
    (Nat.gcd (H.index - 1).factorial (Nat.card H) = 1 → H.Normal) ∧
    (Nat.card H = 9 → H.normalCore.relIndex H ∣ 3 →
      Nat.card H.normalCore = 9 ∨ Nat.card H.normalCore = 3) ∧
    (Nat.card H = 25 → H.normalCore.relIndex H ∣ 5 →
      Nat.card H.normalCore = 25 ∨ Nat.card H.normalCore = 5) := by
  have bound := Nat.dvd_gcd (factorialBound H) (H.normalCore.relIndex_dvd_card H)
  have size := H.normalCore.relIndex_mul_card H
  rw [inf_eq_left.mpr H.normalCore_le] at size
  refine ⟨by unfold row; decide, H.index_eq_card_div, bound, ?_, ?_, ?_⟩
  · intro gcd
    rw [gcd] at bound
    have eq := le_antisymm (Subgroup.relIndex_eq_one.mp (Nat.eq_one_of_dvd_one bound))
      H.normalCore_le
    exact eq.symm ▸ H.normalCore_normal
  · intro h d
    rcases (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ d with e | e <;>
      rw [e] at size <;> omega
  · intro h d
    rcases (show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _ d with e | e <;>
      rw [e] at size <;> omega

#print axioms certificate
end Arche.Developments.ActionsSmallestPrimeIndexImageOrOrbits.Check09

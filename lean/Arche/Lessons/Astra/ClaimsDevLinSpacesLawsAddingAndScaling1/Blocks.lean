import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace Arche.Lessons.Astra.ClaimsDevLinSpacesLawsAddingAndScaling1.Blocks

def total (a : ℕ → ℤ) (m : ℕ) := ∑ i ∈ Finset.range m, a (i + 1)

def Follows (a : ℕ → ℤ) := ∀ n : ℕ, 1 ≤ n → a (n+2) = a (n+1) + a n

private theorem blocks (p : ℤ) (k : ℕ)
    (one : ∀ b, Follows b → p ∣ total b k)
    (a) (ha : Follows a) (m : ℕ) (hm : k ∣ m) : p ∣ total a m := by
  obtain ⟨q, rfl⟩ := hm
  induction q with
  | zero => simp [total]
  | succ q ih =>
    rw [Nat.mul_succ, total, Finset.sum_range_add]
    refine dvd_add ih ?_
    have h := one (fun i => a (k*q+i)) (fun n hn => by
      simp only [← Nat.add_assoc]
      exact ha _ (by omega))
    simpa only [total, Nat.add_assoc] using h

private theorem block10 (a) (ha : Follows a) : (11 : ℤ) ∣ total a 10 := by
  refine ⟨5 * a 1 + 8 * a 2, ?_⟩
  simp only [total, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
  rw [ha 8 (by decide)]
  rw [ha 7 (by decide)]
  rw [ha 6 (by decide)]
  rw [ha 5 (by decide)]
  rw [ha 4 (by decide)]
  rw [ha 3 (by decide)]
  rw [ha 2 (by decide)]
  rw [ha 1 (by decide)]
  ring

private theorem block18 (a) (ha : Follows a) : (19 : ℤ) ∣ total a 18 := by
  refine ⟨136 * a 1 + 220 * a 2, ?_⟩
  simp only [total, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
  rw [ha 16 (by decide)]
  rw [ha 15 (by decide)]
  rw [ha 14 (by decide)]
  rw [ha 13 (by decide)]
  rw [ha 12 (by decide)]
  rw [ha 11 (by decide)]
  rw [ha 10 (by decide)]
  rw [ha 9 (by decide)]
  rw [ha 8 (by decide)]
  rw [ha 7 (by decide)]
  rw [ha 6 (by decide)]
  rw [ha 5 (by decide)]
  rw [ha 4 (by decide)]
  rw [ha 3 (by decide)]
  rw [ha 2 (by decide)]
  rw [ha 1 (by decide)]
  ring

private theorem block14 (a) (ha : Follows a) : (29 : ℤ) ∣ total a 14 := by
  refine ⟨13 * a 1 + 21 * a 2, ?_⟩
  simp only [total, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd]
  rw [ha 12 (by decide)]
  rw [ha 11 (by decide)]
  rw [ha 10 (by decide)]
  rw [ha 9 (by decide)]
  rw [ha 8 (by decide)]
  rw [ha 7 (by decide)]
  rw [ha 6 (by decide)]
  rw [ha 5 (by decide)]
  rw [ha 4 (by decide)]
  rw [ha 3 (by decide)]
  rw [ha 2 (by decide)]
  rw [ha 1 (by decide)]
  ring

theorem certificate (a : ℕ → ℤ)
    (ha : ∀ n : ℕ, 1 ≤ n → a (n+2) = a (n+1) + a n) :
    (19 : ℤ) ∣ total a 18 ∧ (29 : ℤ) ∣ total a 14 ∧
    (∀ m : ℕ, 10 ∣ m → (11 : ℤ) ∣ total a m) ∧
    (∀ m : ℕ, 18 ∣ m → (19 : ℤ) ∣ total a m) ∧
    (∀ m : ℕ, 14 ∣ m → (29 : ℤ) ∣ total a m) :=
  ⟨block18 a ha, block14 a ha, blocks 11 10 block10 a ha,
    blocks 19 18 block18 a ha, blocks 29 14 block14 a ha⟩

end Arche.Lessons.Astra.ClaimsDevLinSpacesLawsAddingAndScaling1.Blocks

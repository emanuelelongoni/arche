import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopNearnessBaseCriterionAFewSets1.Primes

def progression (a d : ℤ) : Set ℤ := {z | ∃ k : ℤ, z = a + k*d}

def product (F : Finset ℕ) := ∏ p ∈ F, p

theorem certificate :
    product ∅ = 1 ∧
    (∀ F : Finset ℕ, (∀ p ∈ F, Nat.Prime p) →
      let D := product F
      1 < D+1 ∧ (↑(D+1) : ℤ) ∈ progression 1 D ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ D+1 → p ∉ F) ∧
    (let F : Finset ℕ := {2,3,5,7,11,13}
     (∀ p ∈ F, Nat.Prime p) ∧ product F + 1 = 30031 ∧
     30031 = 59 * (509 : ℕ) ∧ ¬ Nat.Prime (product F + 1)) := by
  refine ⟨by simp [product], ?_, ?_⟩
  · intro F h D
    have pos : 0 < D := Finset.prod_pos fun p hp => (h p hp).pos
    refine ⟨by omega, ⟨1, by simp [add_comm]⟩, ?_⟩
    intro p hp hd mem
    have hd' : p ∣ D := Finset.dvd_prod_of_mem id mem
    exact hp.not_dvd_one ((Nat.dvd_add_right hd').mp hd)
  · dsimp
    refine ⟨?_, ?_, by norm_num, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      intro p h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · decide
    · have eq : product {2,3,5,7,11,13} + 1 = 59 * 509 := by decide
      rw [eq]
      exact Nat.not_prime_mul (by decide) (by decide)
end Arche.Lessons.Astra.ClaimsDevTopNearnessBaseCriterionAFewSets1.Primes

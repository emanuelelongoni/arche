import Mathlib

namespace Arche.Lessons.Astra.ClaimsAQuestionOfYourOwn1.Twos

open Finset

lemma sum_formula (m k : ℕ) (hm : 0 < m) :
    ∑ i ∈ range k, (m + 2*i) = k * (m+k-1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_eq_add_one, show r+1+k-1 = r+k by omega]
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

theorem steps_of_two (n : ℕ) (hn : 0 < n) :
    (∃ m k : ℕ, 0 < m ∧ 2 ≤ k ∧ ∑ i ∈ range k, (m + 2*i) = n) ↔
      n ≠ 1 ∧ ¬ Nat.Prime n := by
  constructor
  · rintro ⟨m,k,hm,hk,eq⟩
    rw [sum_formula m k hm] at eq
    rw [← eq, Nat.prime_mul_iff]
    have h : 2 ≤ m+k-1 := by omega
    have le := Nat.mul_le_mul hk h
    omega
  · rintro ⟨ne,hp⟩
    obtain ⟨a,b,ha,hb,eq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
    have large (u v : ℕ) (hv : v < n) (e : u*v = n) : 2 ≤ u := by
      by_contra h
      rcases show u = 0 ∨ u = 1 by omega with rfl|rfl <;> simp at e <;> omega
    have pair : ∃ k l : ℕ, 2 ≤ k ∧ k ≤ l ∧ k*l = n := by
      rcases le_total a b with h|h
      · exact ⟨a,b,large _ _ hb eq,h,eq⟩
      · rw [mul_comm] at eq
        exact ⟨b,a,large _ _ ha eq,h,eq⟩
    obtain ⟨k,l,hk,hl,he⟩ := pair
    refine ⟨l-k+1,k,by omega,hk,?_⟩
    rw [sum_formula _ _ (by omega),show l-k+1+k-1 = l by omega,he]

end Arche.Lessons.Astra.ClaimsAQuestionOfYourOwn1.Twos

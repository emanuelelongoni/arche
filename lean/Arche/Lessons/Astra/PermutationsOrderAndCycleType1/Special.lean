import Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Shared

namespace Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Special

open Finset Shared

/-- One bracket of length k and n-k singleton brackets. -/
def single (n k : ℕ) (i : Fin n) : ℕ :=
  if i.val+1 = 1 then n-k else if i.val+1 = k then 1 else 0

/-- When n=1 the unique bracket is itself a singleton. -/
def full (n : ℕ) (i : Fin n) : ℕ := if i.val+1 = n then 1 else 0

def Cases : Prop :=
  (∀ n k : ℕ, 2 ≤ k → k ≤ n →
    number (single n k) = n.factorial / (k * (n-k).factorial) ∧
    number (single n k) = n.choose k * (k-1).factorial) ∧
  (∀ n : ℕ, 1 ≤ n → number (full n) = (n-1).factorial)

lemma factorial_splitting {k : ℕ} (h : 1 ≤ k) :
    k.factorial = k * (k-1).factorial := by
  simpa only [Nat.sub_add_cancel h] using Nat.factorial_succ (k-1)

theorem cases_of_formula (formula : ∀ (n : ℕ) (m : Fin n → ℕ),
    (∑ i, (i.val+1) * m i) = n →
    number m = n.factorial / (∏ i : Fin n, (i.val+1)^(m i) * (m i).factorial)) :
    Cases := by
  constructor
  · intro n k hk hn
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨k-1,by omega⟩
    have hab : a ≠ b := by simp [a,b]; omega
    have ha : a.val+1 = 1 := rfl
    have hb : b.val+1 = k := Nat.sub_add_cancel (by omega)
    have ma : single n k a = n-k := by simp [single,ha]
    have mb : single n k b = 1 := by simp [single,hb,show k ≠ 1 by omega]
    have other (i : Fin n) (_ : i ∈ univ) (hi : i ∉ ({a,b} : Finset (Fin n))) :
        single n k i = 0 := by
      have h1 : i.val+1 ≠ 1 := by
        intro h
        have : i = a := Fin.ext (by omega)
        simp [this] at hi
      have h2 : i.val+1 ≠ k := by
        intro h
        have : i = b := Fin.ext (by omega)
        simp [this] at hi
      simp only [single, ite_eq_right h1, ite_eq_right h2]
    have weight : (∑ i : Fin n, (i.val+1) * single n k i) = n := by
      rw [← sum_subset (subset_univ ({a,b} : Finset (Fin n)))
        (by intro i h hi; simp [other i h hi])]
      simp [hab,ma,mb,ha,hb,Nat.sub_add_cancel hn]
    have divisor : (∏ i : Fin n, (i.val+1)^(single n k i) * (single n k i).factorial) =
        k * (n-k).factorial := by
      rw [← prod_subset (subset_univ ({a,b} : Finset (Fin n)))
        (by intro i h hi; simp [other i h hi])]
      simp [hab,ma,mb,ha,hb,mul_comm]
    rw [formula n _ weight, divisor]
    refine ⟨rfl,?_⟩
    symm
    apply Nat.eq_div_of_mul_eq_right (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _))
    rw [← Nat.choose_mul_factorial_mul_factorial hn,
      factorial_splitting (show 1 ≤ k by omega)]
    ring
  · intro n hn
    let a : Fin n := ⟨n-1,by omega⟩
    have ha : a.val+1 = n := Nat.sub_add_cancel hn
    have other (i : Fin n) (hi : i ≠ a) : full n i = 0 := by
      have h : i.val+1 ≠ n := fun e => hi (Fin.ext (by omega))
      simp [full,h]
    have weight : (∑ i : Fin n, (i.val+1) * full n i) = n := by
      rw [sum_eq_single_of_mem a (mem_univ _) (by intro i _ h; simp [other i h])]
      simp [full,ha]
    have divisor : (∏ i : Fin n, (i.val+1)^(full n i) * (full n i).factorial) = n := by
      rw [prod_eq_single_of_mem a (mem_univ _) (by intro i _ h; simp [other i h])]
      simp [full,ha]
    rw [formula n _ weight,divisor,factorial_splitting hn,Nat.mul_div_cancel_left _ hn]

end Arche.Lessons.Astra.PermutationsOrderAndCycleType1.Special

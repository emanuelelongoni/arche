import Mathlib

namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Pairs
open Finset

def Pairing (n : ℕ) (f : ℕ → ℕ) :=
  ∀ j ∈ Icc 1 (2*n), f j ∈ Icc 1 (2*n) ∧ f (f j) = j ∧ f j ≠ j ∧ (j + f j).Prime

lemma pair (n : ℕ) : ∃ f, Pairing n f := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · exact ⟨id,by simp [Pairing,hn]⟩
    obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*n) (by omega)
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    let m := k-n
    have small : m < n := by unfold m; omega
    have eq : p = 2*n+2*m+1 := by unfold m; omega
    obtain ⟨g,hg⟩ := ih m small
    refine ⟨fun j => if j ≤ 2*m then g j else p-j, ?_⟩
    intro j hj
    rw [mem_Icc] at hj
    by_cases h : j ≤ 2*m
    · obtain ⟨a,b,c,d⟩ := hg j (mem_Icc.mpr ⟨hj.1,h⟩)
      rw [mem_Icc] at a
      simp only [ite_eq_left h,ite_eq_left a.2,mem_Icc]
      exact ⟨⟨a.1,by omega⟩,b,c,d⟩
    · have ht : ¬ p-j ≤ 2*m := by omega
      simp only [ite_eq_right h,ite_eq_right ht,mem_Icc]
      exact ⟨⟨by omega,by omega⟩,by omega,by omega,by rwa [show j+(p-j) = p by omega]⟩

/-- The pairing is a fixed-point-free involution. Each pair is counted
exactly once by its smaller entry. -/
theorem certificate (n : ℕ) :
    ∃ f, Pairing n f ∧ #{j ∈ Icc 1 (2*n) | j < f j} = n := by
  obtain ⟨f,h⟩ := pair n
  let s := Icc 1 (2*n)
  have eq : #{j ∈ s | j < f j} = #{j ∈ s | ¬ j < f j} := by
    apply card_bij' (fun j _ => f j) (fun j _ => f j)
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      obtain ⟨c,d,_⟩ := h j a
      exact mem_filter.mpr ⟨c,by rw [d]; omega⟩
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      obtain ⟨c,d,e,_⟩ := h j a
      exact mem_filter.mpr ⟨c,by rw [d]; omega⟩
    · exact fun j hj => (h j (mem_filter.mp hj).1).2.1
    · exact fun j hj => (h j (mem_filter.mp hj).1).2.1
  refine ⟨f,h,?_⟩
  have tot := card_filter_add_card_filter_not (s := s) (fun j => j < f j)
  have cs : #s = 2*n := by simp [s]
  change #{j ∈ s | j < f j} = n
  omega

end Arche.Lessons.Astra.ClaimsPrimesFirst1.Pairs

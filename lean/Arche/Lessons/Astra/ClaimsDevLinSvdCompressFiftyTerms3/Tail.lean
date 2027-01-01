import Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Residual

open Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Residual
open Finset

namespace Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms3.Tail

variable {m n : ℕ}

lemma sum_tail (A : Table m n) (k : ℕ) (hk : k < n) :
    (∑ i : Fin n, if i.val < k then (0 : ℝ) else (decomp A).σ i ^ 2) =
      ∑ i : Fin n, sv A (k+i.val) ^ 2 := by
  let f := fun j : ℕ => if j < k then (0 : ℝ) else sv A j ^ 2
  have early : ∑ j ∈ range k, f j = 0 := by
    exact sum_eq_zero fun j hj => ite_eq_left (mem_range.mp hj)
  calc
    _ = ∑ j ∈ range n, f j := by rw [← Fin.sum_univ_eq_sum_range]; simp [f, sv]
    _ = ∑ j ∈ range (n-k), sv A (k+j) ^ 2 := by
      have e := sum_range_add f k (n-k)
      rw [Nat.add_sub_of_le hk.le, early, zero_add] at e
      rw [e]
      exact sum_congr rfl fun j _ => ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right k j))
    _ = ∑ j ∈ range n, sv A (k+j) ^ 2 := by
      apply sum_subset (range_mono (Nat.sub_le n k))
      intro j _ hj
      have h : ¬ k+j < n := by rw [mem_range] at hj; omega
      simp [sv, h]
    _ = _ := (Fin.sum_univ_eq_sum_range (fun j => sv A (k+j) ^ 2) n).symm

end Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms3.Tail

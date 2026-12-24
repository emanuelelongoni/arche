import Mathlib

namespace Arche.Lessons.Counting.Binomial
open Finset

private lemma complements (n k : ℕ) (h : k ≤ n) : n.choose k = n.choose (n-k) := by
  let s := range n
  have aux (i : ℕ) : #(s.powersetCard i) = n.choose i := by simp [s]
  rw [← aux, ← aux]
  apply card_bij' (fun t _ => s \ t) (fun t _ => s \ t)
  · intro t ht
    obtain ⟨a,b⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset a,b]; simp [s]⟩
  · intro t ht
    obtain ⟨a,b⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset a,b]; simp [s]; omega⟩
  all_goals exact fun t ht => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ht).1

private lemma lastElement (n k : ℕ) :
    (n+1).choose (k+1) = n.choose k + n.choose (k+1) := by
  let s := range n
  have hn : n ∉ s := by simp [s]
  have split := powersetCard_succ_insert hn k
  have dis : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert n)) := by
    rw [disjoint_left]
    intro t ht hu
    obtain ⟨u,_,rfl⟩ := mem_image.mp hu
    exact hn ((mem_powersetCard.mp ht).1 (mem_insert_self ..))
  have inj : Set.InjOn (fun t : Finset ℕ => insert n t) (s.powersetCard k : Set (Finset ℕ)) := by
    intro t ht u hu e
    have a : n ∉ t := fun h => hn ((mem_powersetCard.mp ht).1 h)
    have b : n ∉ u := fun h => hn ((mem_powersetCard.mp hu).1 h)
    simpa [a,b] using congrArg (fun v : Finset ℕ => v.erase n) e
  have h := congrArg Finset.card split
  rw [card_union_of_disjoint dis, card_image_of_injOn inj] at h
  simpa [s, ← range_add_one, add_comm (n.choose (k+1))] using h

/-- comb.count.pascal.proof. Complements, the last point, then successive maximum layers. -/
theorem pascal (n k : ℕ) :
    (k ≤ n → n.choose k = n.choose (n-k)) ∧
    (n+1).choose (k+1) = n.choose k + n.choose (k+1) ∧
    (∑ m ∈ range (n+1), m.choose k) = (n+1).choose (k+1) := by
  refine ⟨complements n k, lastElement n k, ?_⟩
  -- Adding m introduces precisely the subsets with maximum m.
  suffices ∀ r : ℕ, (∑ m ∈ range r, m.choose k) = r.choose (k+1) from this _
  intro r
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih, lastElement r k, add_comm]

variable {R : Type*} [Ring R] {x y : R}

private lemma expand (h : Commute x y) (n : ℕ) :
    (x+y)^n = ∑ t ∈ (range n).powerset, x^#t * y^(n-#t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_add, sum_mul, sum_mul, range_add_one,
      sum_powerset_insert (notMem_range_self), add_comm]
    congr 1
    · apply sum_congr rfl
      intro t ht
      have a := card_le_card (mem_powerset.mp ht)
      rw [card_range] at a
      rw [Nat.succ_sub a, pow_succ, mul_assoc]
    · apply sum_congr rfl
      intro t ht
      have a : n ∉ t := fun e => notMem_range_self ((mem_powerset.mp ht) e)
      rw [card_insert_of_notMem a, Nat.add_sub_add_right, pow_succ x,
        mul_assoc, mul_assoc, (h.pow_right _).eq]

/-- comb.count.binomial-theorem.proof-by-choosing. Group factor choices by size. -/
theorem choosing (h : Commute x y) (n : ℕ) :
    (x+y)^n = ∑ k ∈ range (n+1), (n.choose k : R) * (x^k * y^(n-k)) := by
  rw [expand h, sum_powerset, card_range]
  apply sum_congr rfl
  intro k _
  simpa [nsmul_eq_mul] using sum_powersetCard k (range n) (fun j => x^j * y^(n-j))

/-- comb.count.binomial-theorem.proof-by-induction. Separate endpoints and add neighbours. -/
theorem inductionFormula (h : Commute x y) (n : ℕ) :
    (x+y)^n = ∑ k ∈ range (n+1), (n.choose k : R) * (x^k * y^(n-k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_add, sum_mul, sum_mul]
    conv_lhs =>
      lhs; rw [sum_range_succ]
    conv_lhs =>
      rhs; rw [sum_range_succ']
    conv_rhs =>
      rw [sum_range_succ, sum_range_succ']
    rw [add_add_add_comm, ← sum_add_distrib, add_assoc]
    have middle : ∀ k ∈ range n,
        (n.choose k : R) * (x^k * y^(n-k)) * x +
        (n.choose (k+1) : R) * (x^(k+1) * y^(n-(k+1))) * y =
        ((n+1).choose (k+1) : R) * (x^(k+1) * y^(n+1-(k+1))) := by
      intro k hk
      have a := mem_range.mp hk
      rw [lastElement, Nat.cast_add, add_mul, Nat.add_sub_add_right,
        mul_assoc, mul_assoc (n.choose (k+1) : R), mul_assoc, (h.pow_right _).symm.eq,
        ← mul_assoc (x^k), ← pow_succ, mul_assoc (x^(k+1)), ← pow_succ,
        show n-(k+1)+1 = n-k by omega]
    rw [sum_congr rfl middle]
    simp [pow_succ, add_comm]

end Arche.Lessons.Counting.Binomial

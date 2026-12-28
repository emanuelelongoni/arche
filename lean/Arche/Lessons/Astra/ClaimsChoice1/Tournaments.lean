import Mathlib
#print axioms Multiset.choose
#print axioms Multiset.choose_mem
#print axioms Multiset.filter_add_not
#print axioms Multiset.nodup_of_le
#print axioms Multiset.nodup_singleton
#print axioms Multiset.mem_singleton
#print axioms Multiset.sum_map_add
#print axioms Multiset.map_cons
#print axioms Multiset.sum_zero
#print axioms Multiset.map_zero
#print axioms Multiset.card_zero
#print axioms Multiset.card_add
#print axioms Multiset.mem_add
#print axioms Multiset.nonempty_iff_ne_zero
#print axioms Multiset.card_eq_zero
#print axioms Multiset.mem_of_le
#print axioms Multiset.eq_of_le_of_card_le
#print axioms Multiset.filter_eq_self
#print axioms Multiset.mem_filter
#print axioms Multiset.filter_cons
#print axioms Multiset.Nodup.filter
#print axioms Multiset.sum_map_congr
#print axioms Multiset.sum_map_le_sum
#print axioms Multiset.sum_map_eq_zero
#print axioms Multiset.countP_eq_card_filter
#print axioms Multiset.card_map
#print axioms Nat.le_of_lt_succ
theorem test (n : ℕ) (h : 2*n ≤ 6) : n ≤ 3 := by omega
#print axioms test
theorem test2 (n : ℕ) : n*n = n^2 := by ring
#print axioms test2
#check Multiset.sum_map_add
#check Multiset.eq_of_le_of_card_le
#check Multiset.card_filter_le
#check Multiset.filter_eq_self
#check Multiset.card_eq_zero

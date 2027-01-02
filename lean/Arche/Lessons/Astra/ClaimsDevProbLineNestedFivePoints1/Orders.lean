import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Orders

def orders : Finset (List ℤ) :=
  ⟨([1,2,3,4,5] : List ℤ).permutations', (List.permutations_perm_permutations' _).nodup_iff.mp (List.nodup_permutations _ (by decide))⟩

def score (y : List ℤ) : ℤ := -2 * y[0]! - y[1]! + y[3]! + 2 * y[4]!

noncomputable def slope (y : List ℤ) : ℝ := (score y : ℝ) / 10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma counts :
    (orders.filter fun y => score y = 10).card = 1 ∧
    (orders.filter fun y => score y = 9).card = 4 ∧
    (orders.filter fun y => score y = 8).card = 3 ∧
    (orders.filter fun y => 10 < score y).card = 0 ∧
    (orders.filter fun y => 8 ≤ |score y|).card = 16 ∧
    (orders.filter fun y => 8 ≤ score y).card = 8 ∧
    (orders.filter fun y => score y ≤ -8).card = 8 := by
  decide +kernel

theorem certificate :
    (∀ y, y ∈ orders ↔ y.Perm [1,2,3,4,5]) ∧ orders.card = 120 ∧
    (orders.filter fun y => slope y = 1).card = 1 ∧
    (orders.filter fun y => slope y = 9/10).card = 4 ∧
    (orders.filter fun y => slope y = 8/10).card = 3 ∧
    (∀ y ∈ orders, slope y ≤ 1) ∧
    (orders.filter fun y => 8/10 ≤ |slope y|).card = 16 ∧
    (orders.filter fun y => 8/10 ≤ slope y).card = 8 ∧
    (orders.filter fun y => slope y ≤ -(8/10)).card = 8 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := counts
  refine ⟨fun _ => List.mem_permutations', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · rw [← a]
    congr 1
    apply Finset.filter_congr
    intro y _
    simp [slope,div_eq_iff (by norm_num : (10:ℝ) ≠ 0)]
    norm_cast
  · rw [← b]
    congr 1
    apply Finset.filter_congr
    intro y _
    rw [slope,div_left_inj₀ (by norm_num : (10:ℝ) ≠ 0)]
    norm_cast
  · rw [← c]
    congr 1
    apply Finset.filter_congr
    intro y _
    rw [slope,div_left_inj₀ (by norm_num : (10:ℝ) ≠ 0)]
    norm_cast
  · intro y hy
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at d
    rw [slope,div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast not_lt.mp (d hy)
  · rw [← e]
    congr 1
    apply Finset.filter_congr
    intro y _
    rw [slope,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 10),
      div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 10)]
    norm_cast
  · refine Eq.trans ?_ f
    congr 1
    apply Finset.filter_congr
    intro y _
    rw [slope,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 10)]
    norm_cast
  · refine Eq.trans ?_ g
    congr 1
    apply Finset.filter_congr
    intro y _
    rw [slope,← neg_div,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 10)]
    norm_cast

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Orders

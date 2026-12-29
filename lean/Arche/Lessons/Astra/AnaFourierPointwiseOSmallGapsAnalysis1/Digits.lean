import Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Series

/-! Check the six displayed decimal prefixes by rational interval arithmetic. Use the even and odd partial sums for rigorous lower and upper bounds. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Digits

open Set Metric Filter Topology
open scoped unitInterval
open Real Function _root_.MeasureTheory Shared Series
open scoped Classical
set_option maxHeartbeats 650000


open scoped Nat

def value (x : ℝ) (j : ℕ) := x^(2*j+1) / ((2*(j:ℝ)+1) * ↑(2*j+1)!)

lemma check (j : ℕ) (d : ℝ) (a : d ≤ value 3.1415926 j)
    (b : value 3.1415927 j ≤ d + 0.00001) :
    d ≤ whole j ∧ whole j ≤ d + 0.00001 := by
  refine ⟨a.trans ?_,le_trans ?_ b⟩ <;> unfold value whole <;> gcongr
  · linarith [pi_gt_d20]
  · linarith [pi_lt_d20]

theorem digits :
    1.8518 < S ∧ S < 1.8527 := by
  have a := check 0 3.14159 (by norm_num [value,Nat.factorial]) (by norm_num [value,Nat.factorial])
  have b := check 1 1.72257 (by norm_num [value,Nat.factorial]) (by norm_num [value,Nat.factorial])
  have c := check 2 0.51003 (by norm_num [value,Nat.factorial]) (by norm_num [value,Nat.factorial])
  have d := check 3 0.08560 (by norm_num [value,Nat.factorial]) (by norm_num [value,Nat.factorial])
  have e := check 4 0.00912 (by norm_num [value,Nat.factorial]) (by norm_num [value,Nat.factorial])
  have f := check 5 0.00067 (by norm_num [value,Nat.factorial]) (by norm_num [value,Nat.factorial])
  obtain ⟨l,u⟩ := bracket
  norm_num [Finset.sum_range_succ] at l u
  constructor <;> linarith

end Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Digits

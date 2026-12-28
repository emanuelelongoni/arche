import Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Look

open Shared MeasureTheory Set
noncomputable section

/-- Linear reconstruction with the common endpoint assigned to the cell on its right. -/
def P (v : ℤ → ℝ) (x : ℝ) : ℝ :=
  let j := ⌊x + 1/2⌋
  v j + Shared.slope v j * (x - j)

theorem cell (v : ℤ → ℝ) (j : ℤ) (x : ℝ) (hx : x ∈ Ico ((j:ℝ)-1/2) (j+1/2)) :
    P v x = v j + Shared.slope v j * (x - j) := by
  have e : ⌊x + 1/2⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [P, e]

private lemma piece (v : ℤ → ℝ) (j : ℤ) (r a b : ℝ) (hab : a ≤ b)
    (lo : (j:ℝ)-1/2 ≤ a-r) (hi : b-r ≤ (j:ℝ)+1/2) :
    IntervalIntegrable (fun x => P v (x-r)) volume a b ∧
    (∫ x in a..b, P v (x-r)) =
      (b-a)*v j + Shared.slope v j * ((b^2-a^2)/2 - (b-a)*(r+j)) := by
  let g (x : ℝ) := v j + Shared.slope v j * (x - (r+j))
  have eq : (fun x => P v (x-r)) =ᵐ[volume.restrict (uIoc a b)] g := by
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    have ne : ∀ᵐ x : ℝ ∂volume, x ≠ b := by simp [ae_iff]
    filter_upwards [ne] with x hx h
    rw [uIoc_of_le hab] at h
    have lt := lt_of_le_of_ne h.2 hx
    rw [cell v j _ ⟨by linarith [h.1], by linarith⟩]
    unfold g
    ring
  have hg : Continuous g := by unfold g; fun_prop
  refine ⟨(hg.intervalIntegrable _ _).congr_ae eq.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict eq]
  unfold g
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const]
  rfl

/-- The shifted cell is the union of a piece of length r from the preceding cell
and a piece of length 1-r from the current one. -/
lemma mean (r : ℝ) (h : 0 ≤ r) (k : r ≤ 1) (v : ℤ → ℝ) (j : ℤ) :
    IntervalIntegrable (fun x => P v (x-r)) volume ((j:ℝ)-1/2) (j+1/2) ∧
    (∫ x in (j:ℝ)-1/2..j+1/2, P v (x-r)) = rule r v j := by
  obtain ⟨li,le⟩ := piece v (j-1) r ((j:ℝ)-1/2) (j-1/2+r) (by linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨ri,re⟩ := piece v j r ((j:ℝ)-1/2+r) (j+1/2)
    (by linarith) (by linarith) (by linarith)
  refine ⟨li.trans ri, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals li ri, le, re, rule]
  push_cast
  ring

private lemma gentle (a b : ℝ) : |minmod a b| ≤ |a| ∧ |minmod a b| ≤ |b| := by
  unfold minmod
  split_ifs <;> simp_all [abs_nonneg]; linarith

/-- Each new value lies between the old value and its left neighbour. -/
lemma local_bounds (r : ℝ) (h : 0 ≤ r) (k : r ≤ 1) (v : ℤ → ℝ) (j : ℤ) :
    rule r v j ∈ uIcc (v j) (v (j-1)) := by
  have bound : |Shared.slope v j - Shared.slope v (j-1)| ≤ 2 * |v j - v (j-1)| := by
    have hj : |Shared.slope v j| ≤ |v j - v (j-1)| := (gentle _ _).1
    have hl : |Shared.slope v (j-1)| ≤ |v j - v (j-1)| := by
      unfold Shared.slope
      rw [sub_add_cancel]
      exact (gentle _ _).2
    linarith [abs_sub (Shared.slope v j) (Shared.slope v (j-1))]
  let err := r*(1-r)/2 * (Shared.slope v j - Shared.slope v (j-1))
  have hh : 0 ≤ 1-r := by linarith
  have est : |err| ≤ r*(1-r) * |v j - v (j-1)| := by
    unfold err
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r*(1-r)/2)]
    linarith [mul_le_mul_of_nonneg_left bound (show 0 ≤ r*(1-r)/2 by positivity)]
  have l := abs_le.mp (est.trans (mul_le_mul_of_nonneg_right
    (show r*(1-r) ≤ r by nlinarith) (abs_nonneg _)))
  have u := abs_le.mp (est.trans (mul_le_mul_of_nonneg_right
    (show r*(1-r) ≤ 1-r by nlinarith) (abs_nonneg _)))
  change (1-r)*v j + r*v (j-1) - err ∈ _
  rcases le_total (v j) (v (j-1)) with e|e
  · rw [uIcc_of_le e]
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at l u
    constructor <;> linarith
  · rw [uIcc_of_ge e]
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at l u
    constructor <;> linarith

/-- m4. The integral is the mean since the cell has length one. -/
theorem certificate :
    (∀ v (j : ℤ) x, x ∈ Ico ((j:ℝ)-1/2) (j+1/2) → P v x = v j + Shared.slope v j * (x-j)) ∧
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ v : ℤ → ℝ,
      (∀ j : ℤ, IntervalIntegrable (fun x => P v (x-r)) volume ((j:ℝ)-1/2) (j+1/2) ∧
        (∫ x in (j:ℝ)-1/2..j+1/2, P v (x-r)) = rule r v j) ∧
      (Antitone v → Antitone (rule r v)) ∧
      (∀ a b : ℝ, (∀ j, v j ∈ Icc a b) → ∀ j, rule r v j ∈ Icc a b) := by
  refine ⟨cell, fun r h k v => ⟨mean r h k v, ?_, ?_⟩⟩
  · intro hv
    apply antitone_int_of_succ_le
    intro j
    have lo := local_bounds r h k v j
    have hi := local_bounds r h k v (j+1)
    rw [add_sub_cancel_right, uIcc_of_le (hv (by omega))] at hi
    rw [uIcc_of_le (hv (by omega))] at lo
    exact hi.2.trans lo.1
  · intro a b hv j
    exact uIcc_subset_Icc (hv j) (hv (j-1)) (local_bounds r h k v j)

/-- m6. Two adjacent jumps separately produce zero slopes, but their sum has slope 1. -/
theorem nonadditive (r : ℝ) (h : 0 < r) (k : r < 1) :
    ∃ v w : ℤ → ℝ, rule r (v+w) ≠ rule r v + rule r w := by
  let v (j : ℤ) : ℝ := if j < 0 then 0 else 1
  let w (j : ℤ) : ℝ := if j ≤ 0 then 0 else 1
  refine ⟨v,w,fun eq => ?_⟩
  have e := congrFun eq 0
  norm_num [rule, Shared.slope, minmod, v, w] at e
  rcases e with e|e <;> linarith

end
end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Look

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals2.Rest

open Set Filter Topology

noncomputable section

/-- Position in kilometres, measured for 95 minutes including the final rest. -/
def position (t : ℝ) : ℝ :=
  if t ≤ 10 then t / 10
  else if t ≤ 15 then 1
  else if t ≤ 45 then (t - 5) / 10
  else if t ≤ 55 then 4
  else if t ≤ 75 then (t - 15) / 10
  else 6

def arrival (x : ℝ) : ℝ :=
  if x ≤ 1 then 10 * x else if x ≤ 4 then 10 * x + 5 else 10 * x + 15

private lemma first (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 6) :
    IsLeast {t ∈ Icc (0 : ℝ) 95 | position t = x} (arrival x) := by
  obtain ⟨hl, hu⟩ := hx
  constructor
  · refine ⟨?_, ?_⟩
    · unfold arrival
      split_ifs <;> constructor <;> linarith
    · unfold arrival
      split_ifs <;> unfold position <;> split_ifs <;> linarith
  · rintro t ⟨_, e⟩
    unfold position at e
    unfold arrival
    split_ifs at * <;> linarith

private lemma away (x : ℝ) (h : x ≠ 1) (k : x ≠ 4) : ContinuousAt arrival x := by
  rcases h.lt_or_gt with a | a
  · apply (show ContinuousAt (fun y : ℝ => 10 * y) x by fun_prop).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds a] with y hy
    simp [arrival, le_of_lt hy]
  rcases k.lt_or_gt with b | b
  · apply (show ContinuousAt (fun y : ℝ => 10 * y + 5) x by fun_prop).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds a, gt_mem_nhds b] with y hy hz
    simp [arrival, not_le.mpr hy, le_of_lt hz]
  · apply (show ContinuousAt (fun y : ℝ => 10 * y + 15) x by fun_prop).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds a, lt_mem_nhds b] with y hy hz
    simp [arrival, not_le.mpr hy, not_le.mpr hz]

private lemma jump (x : ℝ) (hx : x = 1 ∨ x = 4) :
    ¬ ContinuousWithinAt arrival (Icc 0 6) x := by
  intro hc
  obtain ⟨d, hd, close⟩ := Metric.continuousWithinAt_iff.mp hc 5 (by norm_num)
  let y := x + min (d / 2) 1
  have gt : x < y := lt_add_of_pos_right _ (by positivity)
  have upper : y ≤ x + 1 := add_le_add_right (min_le_right _ _) _
  have near : dist y x < d := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr gt)]
    unfold y
    linarith [min_le_left (d / 2) (1 : ℝ)]
  have within : y ∈ Icc (0 : ℝ) 6 := by rcases hx with h|h <;> constructor <;> linarith
  have e := close within near
  rw [Real.dist_eq] at e
  have gap := (le_abs_self _).trans_lt e
  unfold arrival at gap
  rcases hx with h|h <;> split_ifs at gap <;> linarith

theorem three_rests :
    (∀ x ∈ Icc (0 : ℝ) 6, IsLeast {t ∈ Icc (0 : ℝ) 95 | position t = x} (arrival x)) ∧
    {x ∈ Icc (0 : ℝ) 6 | ¬ ContinuousWithinAt arrival (Icc 0 6) x} = {1, 4} ∧
    {x ∈ Icc (0 : ℝ) 6 | ¬ ContinuousWithinAt arrival (Icc 0 6) x}.ncard = 2 ∧
    arrival 4 = 45 ∧ arrival 6 = 75 := by
  have eq : {x ∈ Icc (0 : ℝ) 6 | ¬ ContinuousWithinAt arrival (Icc 0 6) x} = {1, 4} := by
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun h => ?_, fun h => ⟨?_, jump x h⟩⟩
    · by_contra! e
      exact h.2 (away x e.1 e.2).continuousWithinAt
    · rcases h with rfl | rfl <;> norm_num
  refine ⟨first, eq, ?_, ?_, ?_⟩
  · rw [eq, ncard_pair (by norm_num : (1 : ℝ) ≠ 4)]
  · norm_num [arrival]
  · norm_num [arrival]

end

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals2.Rest

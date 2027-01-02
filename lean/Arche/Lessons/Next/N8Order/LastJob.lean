import Arche.Lessons.Next.N8Order.BusyPlan

/-! `x.set.order.last-job.solution`: until the last job begins, everybody works. No job has to wait for
another. -/

namespace Arche.Lessons.Next.N8Order.LastJob

open Finset BusyPlan

/-- `T'` is the length of a best plan for `m` workers. -/
def Best {J : Type*} [Fintype J] (W : Work J) (m T' : ℕ) : Prop :=
  IsLeast {T | ∃ s, IsPlan W m s ∧ length W s = T} T'

/-- Step 1. In each hour before the start of the last job `m` jobs are worked at, and the last job has `p`
more hours: `m (T - p) + p ≤ S`, where `T - p` is the starting time. -/
lemma full_hours {J : Type*} [Fintype J] {W : Work J} (free : ∀ i j, ¬ W.before i j) {m : ℕ}
    {s : J → ℕ} (busy : Busy W m s) {j : J}
    (last : s j + W.hours j = length W s) : m * s j + W.hours j ≤ total W := by
  -- as `j` waits for no other job
  have full : ∀ t ∈ range (s j), (atWork W s t).card = m := by
    intro t ht
    have ht := mem_range.1 ht
    rcases busy t j ht.le fun i hi => absurd hi (free i j) with e | e
    · exact e
    · omega
  have own : ∀ t ∈ Ico (s j) (length W s), 1 ≤ (atWork W s t).card := by
    intro t ht
    have ht := mem_Ico.1 ht
    exact card_pos.2 ⟨j, mem_atWork.2 ⟨ht.1, by omega⟩⟩
  rw [← sum_atWork s, ← sum_range_add_sum_Ico _ (by omega : s j ≤ length W s), sum_congr rfl full]
  have := sum_le_sum own
  simp only [sum_const, Nat.card_Ico, card_range, smul_eq_mul, mul_one] at this ⊢
  rw [mul_comm]
  omega

/-- Part (a): `T ≤ T' + (m - 1) / m * p`. -/
lemma part_a {J : Type*} [Fintype J] [Nonempty J] {W : Work J} (free : ∀ i j, ¬ W.before i j) {m : ℕ}
    (hm : 1 ≤ m) {s : J → ℕ} (busy : Busy W m s) {j : J}
    (last : s j + W.hours j = length W s) {T' : ℕ} (best : Best W m T') :
    (length W s : ℚ) ≤ T' + (m - 1) / m * W.hours j := by
  have m0 : (0 : ℚ) < m := by exact_mod_cast hm
  have work : (m : ℚ) * s j + W.hours j ≤ total W := by exact_mod_cast full_hours free busy last
  -- by the theorem on busy plans `S ≤ m T'`
  obtain ⟨s', plan', rfl⟩ := best.1
  have low := (((busy_plan W m hm).1.1) s' plan').2
  rw [div_le_iff₀ m0] at low
  have len : (length W s : ℚ) = s j + W.hours j := by exact_mod_cast last.symm
  have e : (length W s' : ℚ) + (m - 1) / m * W.hours j
      = (length W s' * m + (m - 1) * W.hours j) / m := by field_simp
  rw [e, le_div_iff₀ m0, len]
  linarith

/-! ### Step 3: two workers and jobs of `3,3,2,2,2` hours -/

/-- The five jobs. -/
def five : Work (Fin 5) where
  before _ _ := False
  irrefl := by simp
  trans := by simp
  hours := ![3, 3, 2, 2, 2]
  pos := by decide

instance : DecidableRel five.before := fun _ _ => instDecidableFalse

/-- The plan of the prose: `0, 0, 3, 3, 5`. -/
lemma plan_seven : Follows five [0, 1, 2, 3, 4] 2 7 ![0, 0, 3, 3, 5] ∧
    IsPlan five 2 ![0, 0, 3, 3, 5] ∧ Busy five 2 ![0, 0, 3, 3, 5] ∧
    length five ![0, 0, 3, 3, 5] = 7 :=
  ⟨by unfold Follows; decide +kernel, isPlan_of_check (by decide +kernel) (by decide +kernel),
    busy_of_check (by decide +kernel), by decide +kernel⟩

/-- In whichever order jobs of equal length are taken, a list that begins with the longest jobs is finished
after 7 hours, and not earlier. -/
lemma every_order : ∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup →
    [a, b, c, d, e].Pairwise (fun i j => five.hours j ≤ five.hours i) →
    (∀ j, ((follow five [a, b, c, d, e] 2 7).lookup j).isSome) ∧
      ((follow five [a, b, c, d, e] 2 7).map fun x => x.2 + five.hours x.1).max? = some 7 := by
  decide +kernel

/-- One worker does the two jobs of three hours, the other one the three jobs of two hours. This takes `6`
hours, and less is impossible, since `S = 12`. -/
lemma best_six : Best five 2 6 := by
  refine ⟨⟨![0, 3, 0, 2, 4], isPlan_of_check (by decide +kernel) (by decide +kernel), by decide +kernel⟩, ?_⟩
  rintro T ⟨s, plan, rfl⟩
  have low := ((busy_plan five 2 (by norm_num)).1.1 s plan).2
  have S : total five = 12 := by decide +kernel
  rw [S] at low
  norm_num at low
  exact low

/-- `x.set.order.last-job.solution`. (a) `T ≤ T' + (m - 1) / m * p`. (b) If `p ≤ T' / 3`, then `T` is at
most `4 / 3 - 1 / (3 m)` times `T'`. (c) For two workers and jobs of `3,3,2,2,2` hours, beginning with the
longest jobs takes `7` hours, and a best plan takes `6`; the last job takes `2 = 6 / 3` hours, and `7 / 6` is
the factor of (b) for two workers. -/
theorem last_job :
    (∀ (J : Type*) [Fintype J] [Nonempty J] (W : Work J) (m : ℕ) (s : J → ℕ) (j : J) (T' : ℕ),
      1 ≤ m → (∀ i j, ¬ W.before i j) → IsPlan W m s → Busy W m s →
      s j + W.hours j = length W s → Best W m T' →
      (length W s : ℚ) ≤ T' + (m - 1) / m * W.hours j ∧
      ((W.hours j : ℚ) ≤ 1 / 3 * T' → (length W s : ℚ) ≤ (4 / 3 - 1 / (3 * m)) * T')) ∧
    (Follows five [0, 1, 2, 3, 4] 2 7 ![0, 0, 3, 3, 5] ∧
      IsPlan five 2 ![0, 0, 3, 3, 5] ∧ Busy five 2 ![0, 0, 3, 3, 5] ∧
      length five ![0, 0, 3, 3, 5] = 7) ∧
    (∀ a b c d e : Fin 5, [a, b, c, d, e].Nodup →
      [a, b, c, d, e].Pairwise (fun i j => five.hours j ≤ five.hours i) →
      (∀ j, ((follow five [a, b, c, d, e] 2 7).lookup j).isSome) ∧
        ((follow five [a, b, c, d, e] 2 7).map fun x => x.2 + five.hours x.1).max? = some 7) ∧
    Best five 2 6 ∧
    (![0, 0, 3, 3, 5] (4 : Fin 5) + five.hours 4 = 7 ∧ (five.hours 4 : ℚ) = 1 / 3 * 6 ∧
      (4 / 3 - 1 / (3 * (2 : ℕ)) : ℚ) = 7 / 6) := by
  refine ⟨?_, plan_seven, every_order, best_six, by decide, ?_, by norm_num⟩
  · intro J _ _ W m s j T' hm free _ busy last best
    have a := part_a free hm busy last best
    refine ⟨a, fun hp => a.trans ?_⟩
    -- Step 2
    have m0 : (0 : ℚ) < m := by exact_mod_cast hm
    have m1 : (0 : ℚ) ≤ m - 1 := by
      have : (1 : ℚ) ≤ m := by exact_mod_cast hm
      linarith
    calc (T' : ℚ) + (m - 1) / m * W.hours j ≤ T' + (m - 1) / m * (1 / 3 * T') := by gcongr
      _ = (4 / 3 - 1 / (3 * m)) * T' := by field_simp; ring
  · have : five.hours 4 = 2 := by decide
    rw [this]; norm_num

end Arche.Lessons.Next.N8Order.LastJob

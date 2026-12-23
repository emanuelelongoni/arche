import Mathlib

open Filter Finset Topology
namespace Arche.Lessons.Series.Slow

noncomputable def prefixSum (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, a i

/-- ana.series.no-slowest.proof. Index zero denotes the first term. -/
theorem slow (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (hd : ¬ ∃ s, Tendsto (prefixSum a) atTop (𝓝 s)) :
    Tendsto (fun i => 1 / prefixSum a (i+1)) atTop (𝓝 0) ∧
    (¬ ∃ s, Tendsto (prefixSum fun i => a i / prefixSum a (i+1)) atTop (𝓝 s)) ∧
    ∃ s, Tendsto (prefixSum fun i => a i / prefixSum a (i+1)^2) atTop (𝓝 s) := by
  let S := prefixSum a
  have inc (i) : S (i+1) = S i + a i := sum_range_succ a i
  have mono : Monotone S := monotone_nat_of_le_succ fun i => by
    rw [inc]
    exact le_add_of_nonneg_right (ha i).le
  have pos (i) : 0 < S (i+1) := by
    have h : 0 ≤ S i := sum_nonneg fun j _ => (ha j).le
    rw [inc]
    exact add_pos_of_nonneg_of_pos h (ha i)
  have inf := (tendsto_atTop_of_monotone mono).resolve_right hd
  have inv : Tendsto (fun i => 1 / S (i+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (inf.comp (tendsto_add_atTop_nat 1))
  refine ⟨inv, ?_, ?_⟩
  · let f := fun i => a i / S (i+1)
    rintro ⟨s, hs⟩
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hs (1/4) (by norm_num)
    have small : Tendsto (fun k => S m / S k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop inf
    obtain ⟨k, hk, lt⟩ := ((eventually_gt_atTop m).and
      (small.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
    have pk : 0 < S k := (pos m).trans_le (mono hk)
    have bound : 1 - S m/S k ≤ prefixSum f k - prefixSum f m := by
      unfold prefixSum
      rw [← sum_Ico_eq_sub _ hk.le, ← div_self pk.ne', ← sub_div]
      change ((∑ i ∈ range k, a i) - ∑ i ∈ range m, a i) / S k ≤ _
      rw [← sum_Ico_eq_sub _ hk.le, sum_div]
      exact sum_le_sum fun i hi => div_le_div_of_nonneg_left (ha i).le (pos i)
        (mono (mem_Ico.mp hi).2)
    have x : |prefixSum f k - s| < 1/4 := by simpa only [Real.dist_eq] using hm k hk.le
    have y : |prefixSum f m - s| < 1/4 := by simpa only [Real.dist_eq] using hm m le_rfl
    change S m / S k < 1/2 at lt
    linarith [(abs_lt.mp x).2, (abs_lt.mp y).1]
  · let g := fun i => a i / S (i+1)^2
    have cmp (i) : g (i+1) ≤ 1/S (i+1) - 1/S (i+1+1) := by
      have u := pos i
      have v := pos (i+1)
      calc
        _ ≤ a (i+1)/(S (i+1)*S (i+1+1)) := by
          apply div_le_div_of_nonneg_left (ha _).le (mul_pos u v)
          rw [sq]
          exact mul_le_mul_of_nonneg_right (mono (Nat.le_succ _)) v.le
        _ = _ := by
          field_simp
          linarith [inc (i+1)]
    have tel (n) : prefixSum g (n+1) ≤ 1/S 1 + g 0 := by
      unfold prefixSum
      rw [sum_range_succ']
      refine add_le_add ?_ le_rfl
      calc
        _ ≤ ∑ i ∈ range n, (1/S (i+1) - 1/S (i+1+1)) := sum_le_sum fun i _ => cmp i
        _ = 1/S 1 - 1/S (n+1) := sum_range_sub' (fun i => 1/S (i+1)) n
        _ ≤ _ := sub_le_self _ (one_div_nonneg.mpr (pos n).le)
    have gm : Monotone (prefixSum g) := monotone_nat_of_le_succ fun i => by
      unfold prefixSum
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (div_nonneg (ha i).le (sq_nonneg _))
    exact ⟨_, tendsto_atTop_ciSup gm ⟨_, by
      rintro _ ⟨n, rfl⟩
      exact (gm (Nat.le_succ n)).trans (tel n)⟩⟩

end Arche.Lessons.Series.Slow

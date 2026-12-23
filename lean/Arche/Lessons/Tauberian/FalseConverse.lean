import Mathlib

open Filter Finset Topology
noncomputable section
namespace Arche.Lessons.Tauberian.FalseConverse

def a (n : ℕ) : ℝ := (-1)^n * (n+1 : ℝ)
def s (n : ℕ) := ∑ i ∈ range (n+1), a i
def avg (n : ℕ) := (∑ i ∈ range n, s i) / (n : ℝ)

lemma pair (m : ℕ) : s (2*m) = (m:ℝ)+1 ∧ s (2*m+1) = -((m:ℝ)+1) := by
  have step (i : ℕ) : s (i+1) = s i + a (i+1) := sum_range_succ _ _
  have even : s (2*m) = (m:ℝ)+1 := by
    induction m with
    | zero => simp [s,a]
    | succ m ih =>
      rw [show 2*(m+1) = 2*m+1+1 by omega, step, step, ih]
      simp [a, pow_succ, pow_mul]
      ring
  refine ⟨even, ?_⟩
  rw [step, even]
  simp [a, pow_succ, pow_mul]
  ring

lemma totals (m : ℕ) : ∑ i ∈ range (2*m), s i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      (pair m).1, (pair m).2]
    ring

lemma evenAvg (m : ℕ) : avg (2*m) = 0 := by simp [avg, totals]

lemma oddAvg (m : ℕ) : avg (2*m+1) = ((m:ℝ)+1)/(2*m+1) := by
  simp [avg, sum_range_succ, totals, (pair m).1]

lemma oddLimit : Tendsto (fun m => avg (2*m+1)) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun m : ℕ => 1 / (m:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have t := (h.const_add 1).div (h.const_add 2) (by norm_num)
  norm_num at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [oddAvg]
  have : (m:ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

/-- ana.tauberian.false-converse.witness — Abel sum and incompatible averages. -/
theorem witness :
    (∀ x : ℝ, 0 ≤ x → x < 1 → HasSum (fun n => a n * x^n) (1/(1+x)^2)) ∧
    Tendsto (fun x : ℝ => 1/(1+x)^2) (𝓝[<] 1) (𝓝 (1/4)) ∧
    ¬ ∃ l, Tendsto avg atTop (𝓝 l) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx h
    have H := hasSum_choose_mul_geometric_of_norm_lt_one 1
      (r := -x) (by simpa [Real.norm_eq_abs, abs_of_nonneg hx])
    rw [show 1+x = 1 - -x by ring]
    convert H using 1
    funext n
    rw [show -x = -1*x by ring, mul_pow]
    simp [a]
    ring
  · have H : ContinuousAt (fun x : ℝ => 1/(1+x)^2) 1 := by fun_prop (disch := norm_num)
    simpa only [show (1:ℝ)/(1+1)^2 = 1/4 by norm_num] using H.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  · rintro ⟨l, hl⟩
    have he : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
      tendsto_atTop_mono (fun m => show m ≤ 2*m by omega) tendsto_id
    have ho : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
      tendsto_atTop_mono (fun m => by omega) he
    have h0 : l = 0 := tendsto_nhds_unique (hl.comp he)
      (by simp [Function.comp_def, evenAvg])
    linarith [show l = 1/2 from tendsto_nhds_unique (hl.comp ho) oddLimit]

/-- ana.tauberian.false-converse.witness — the final observation on repeated means. -/
theorem repeated :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ range n, avg (i+1)) atTop (𝓝 (1/4)) := by
  have adj : Tendsto (fun i => avg i + avg (i+1)) atTop (𝓝 (1/2)) := by
    have d : Tendsto (fun i : ℕ => i/2) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (2*b)] with i hi
      omega
    apply (oddLimit.comp d).congr
    intro i
    change avg (2*(i/2)+1) = _
    rcases (show i = 2*(i/2) ∨ i+1 = 2*(i/2+1) by omega) with h|h
    · nth_rw 2 [h]
      rw [evenAvg, zero_add, ← h]
    · rw [h, evenAvg, add_zero, show 2*(i/2)+1 = i by omega]
  have z : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * avg n) atTop (𝓝 0) := by
    have b := adj.bddAbove_range
    obtain ⟨B,hB⟩ := b
    have pos (i : ℕ) : 0 ≤ avg i := by
      unfold avg
      rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with h|h
      · rw [h, totals, zero_div]
      · rw [h, sum_range_succ, totals, (pair _).1]
        positivity
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * B) atTop (𝓝 0) by
        simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const B)
    · exact fun n => mul_nonneg (by positivity) (pos n)
    · intro n
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (le_add_of_nonneg_right (pos (n+1))).trans (hB ⟨n,rfl⟩)
  have t := (adj.cesaro.add z).div_const 2
  rw [show ((1:ℝ)/2+0)/2 = 1/4 by norm_num] at t
  apply t.congr
  intro n
  have H := sum_range_succ' avg n
  rw [sum_range_succ, show avg 0 = 0 by simp [avg], add_zero] at H
  simp only [sum_add_distrib, ← H]
  ring

lemma unbounded : ¬ BddBelow (Set.range s) := by
  rintro ⟨B,hB⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (-B)
  have h : B ≤ s (2*m+1) := hB ⟨_,rfl⟩
  rw [(pair m).2] at h
  linarith

/-- ana.tauberian.false-converse.witness — combined certificate. -/
theorem certificate :
    ((∀ x : ℝ, 0 ≤ x → x < 1 → HasSum (fun n => a n * x^n) (1/(1+x)^2)) ∧
    Tendsto (fun x : ℝ => 1/(1+x)^2) (𝓝[<] 1) (𝓝 (1/4)) ∧
    ¬ ∃ l, Tendsto avg atTop (𝓝 l)) ∧
    (Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ i ∈ range n, avg (i+1)) atTop (𝓝 (1/4))) ∧
    ¬ BddBelow (Set.range s) :=
  ⟨witness, repeated, unbounded⟩

end Arche.Lessons.Tauberian.FalseConverse

import Arche.Lessons.Astra.AnaStepsComputation1.Shared

namespace Arche.Lessons.Astra.AnaStepsComputation1.Defect

open Finset Filter Set Shared
open scoped Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Subtract the affine approximation to the solution and the corresponding
constant velocity. Both cancel by consistency. -/
lemma cancellation {m : ℕ} (a b : ℕ → ℝ) (hc : consistent m a b)
    (x g : ℕ → V) (h : ℝ) (u v : V) :
    (∑ j ∈ range (m+1), a j • x j) - h • ∑ j ∈ range m, b j • g j =
    (∑ j ∈ range (m+1), a j • (x j - u - ((j:ℝ)*h) • v)) -
      h • ∑ j ∈ range m, b j • (g j - v) := by
  have aux (j : ℕ) : a j • (((j : ℝ)*h) • v) = (a j * (j:ℝ)) • (h • v) := by
    rw [smul_smul, smul_smul, mul_assoc]
  simp_rw [smul_sub, aux, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [hc.1, hc.2, zero_smul, smul_sub, smul_comm h (∑ j ∈ range m, b j)]
  abel

/-- A one-sided mean value estimate stays valid at either endpoint. -/
lemma affineError {T s t η : ℝ} (y g : ℝ → V)
    (hy : ∀ r ∈ Icc 0 T, HasDerivWithinAt y (g r) (Icc 0 T) r)
    (hs : 0 ≤ s) (ht : t ≤ T) (hst : s ≤ t)
    (hg : ∀ r ∈ Icc s t, ‖g r - g s‖ ≤ η) :
    ‖y t - y s - (t-s) • g s‖ ≤ η*(t-s) := by
  have sub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have hd : ∀ r ∈ Icc s t,
      HasDerivWithinAt (fun z => y z - (z-s) • g s) (g r - g s) (Icc s t) r := by
    intro r hr
    have H := ((hasDerivWithinAt_id r (Icc s t)).sub_const s).smul_const (g s)
    simpa [Pi.sub_def] using ((hy r (sub hr)).mono sub).sub H
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun r hr => hg r ⟨hr.1,hr.2.le⟩) t (right_mem_Icc.mpr hst)
  simpa only [sub_self, zero_smul, sub_zero, sub_right_comm (y t) (y s)] using H

theorem defect [FiniteDimensional ℝ V] {m : ℕ} (hm : 0 < m)
    (a b : ℕ → ℝ) (hc : consistent m a b) {T : ℝ} (ht : 0 < T)
    (f : ℝ → V → V) (y : ℝ → V)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ))
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t)) (Icc 0 T) t)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, k + m ≤ N →
      ‖lhs m a (fun i => y (time T N i)) k -
        rhs m b f T N (fun i => y (time T N i)) k‖ ≤ T / N * ε := by
  let g := fun t => f t (y t)
  have cy : ContinuousOn y (Icc 0 T) := fun t h => (hy t h).continuousWithinAt
  have cg : ContinuousOn g (Icc 0 T) :=
    hf.comp (continuousOn_id.prodMk cy) (fun _ hx => ⟨hx,mem_univ _⟩)
  let A := ∑ j ∈ range (m+1), ‖a j‖ * (j:ℝ)
  let B := ∑ j ∈ range m, ‖b j‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let η := ε / (A+B+1)
  have hη : 0 < η := by unfold η; positivity
  have small : (A+B)*η ≤ ε := by
    unfold η
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cg) η hη
  have htend : Tendsto (fun N : ℕ => (m:ℝ)*(T/N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat T).const_mul (m:ℝ)
  filter_upwards [htend.eventually (gt_mem_nhds hδ)] with N hN
  intro k hk
  let h := T / (N:ℝ)
  have hn : 0 < N := by omega
  have hh : 0 < h := by unfold h; positivity
  let s := time T N k
  let t := fun j => time T N (k+j)
  have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hjt (j : ℕ) (hj : j ≤ m) : t j ≤ T := by
    unfold t time
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k+j ≤ N by omega)) ht.le
  have diff (j : ℕ) : t j - s = (j:ℝ)*h := by
    unfold t s time h
    rw [Nat.cast_add, add_mul, add_sub_cancel_left]
  have hst (j : ℕ) : s ≤ t j := sub_nonneg.mp (by rw [diff]; positivity)
  have close (j : ℕ) (hj : j ≤ m) : ∀ r ∈ Icc s (t j), ‖g r - g s‖ ≤ η := by
    intro r hr
    rw [← dist_eq_norm]
    refine (hu r ⟨hs.trans hr.1,hr.2.trans (hjt j hj)⟩ s
      ⟨hs,(hst j).trans (hjt j hj)⟩ ?_).le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    apply lt_of_le_of_lt (sub_le_sub hr.2 (le_refl s))
    rw [diff]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ m) hh.le) hN
  change ‖(∑ j ∈ range (m+1), a j • y (t j)) - h • ∑ j ∈ range m, b j • g (t j)‖ ≤ h*ε
  rw [cancellation a b hc (fun j => y (t j)) (fun j => g (t j)) h (y s) (g s)]
  apply (norm_sub_le _ _).trans
  apply le_trans (b := A*(η*h) + h*(B*η))
  · apply add_le_add
    · apply (norm_sum_le _ _).trans
      unfold A
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      have H := affineError y g hy hs (hjt j hj') (hst j) (close j hj')
      rw [diff] at H
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq (by ring)
    · rw [norm_smul, Real.norm_of_nonneg hh.le]
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply (norm_sum_le _ _).trans
      unfold B
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (close j (mem_range.mp hj).le _ ⟨hst j,le_rfl⟩)
        (norm_nonneg _)
  · convert mul_le_mul_of_nonneg_left small hh.le using 1
    ring

end Arche.Lessons.Astra.AnaStepsComputation1.Defect

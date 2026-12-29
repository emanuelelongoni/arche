import Mathlib

namespace Arche.Lessons.Astra.AnaStepsComputation4.Local

open Filter Set
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Subtract the line of slope w and apply the mean value bound within the
segment. Derivatives at the endpoints need only be one-sided. -/
lemma segment {T s t ε : ℝ} (y g : ℝ → V) (w : V)
    (hy : ∀ r ∈ Icc 0 T, HasDerivWithinAt y (g r) (Icc 0 T) r)
    (hs : 0 ≤ s) (ht : t ≤ T) (hst : s ≤ t)
    (hg : ∀ r ∈ Icc s t, ‖g r - w‖ ≤ ε) :
    ‖y t - y s - (t-s) • w‖ ≤ ε*(t-s) := by
  have sub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have hd : ∀ r ∈ Icc s t,
      HasDerivWithinAt (fun z => y z - (z-s) • w) (g r - w) (Icc s t) r := by
    intro r hr
    have H := ((hasDerivWithinAt_id r (Icc s t)).sub_const s).smul_const w
    simpa [Pi.sub_def] using ((hy r (sub hr)).mono sub).sub H
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun r hr => hg r ⟨hr.1,hr.2.le⟩) t (right_mem_Icc.mpr hst)
  simpa only [sub_self, zero_smul, sub_zero, sub_right_comm (y t) (y s)] using H

/-- Uniform continuity along the solution controls the deviation of the
weighted velocity from the derivative throughout each new time interval. -/
theorem defect [FiniteDimensional ℝ V] (u v : ℝ) (sum : u + v = 1)
    {T : ℝ} (ht : 0 < T) (f : ℝ → V → V) (y : ℝ → V)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ))
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t)) (Icc 0 T) t)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, k + 2 ≤ N →
      let t := fun j : ℕ => (j:ℝ)*(T/N)
      let g := fun j : ℕ => f (t j) (y (t j))
      ‖y (t (k+2)) - y (t (k+1)) - (T/N) • (v • g (k+1) + u • g k)‖ ≤ T / N * ε := by
  let G := fun t => f t (y t)
  have cy : ContinuousOn y (Icc 0 T) := fun t h => (hy t h).continuousWithinAt
  have cg : ContinuousOn G (Icc 0 T) :=
    hf.comp (continuousOn_id.prodMk cy) (fun _ hx => ⟨hx,mem_univ _⟩)
  let η := ε / (‖v‖ + ‖u‖ + 1)
  have hη : 0 < η := by unfold η; positivity
  have small : (‖v‖ + ‖u‖) * η ≤ ε := by
    unfold η
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cg) η hη
  have htend : Tendsto (fun N : ℕ => 2*(T/N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat T).const_mul (2:ℝ)
  filter_upwards [htend.eventually (gt_mem_nhds hδ)] with N hN
  intro k hk t g
  have hn : 0 < N := by omega
  have hh : 0 ≤ T / N := by positivity
  have time0 : 0 ≤ t k := mul_nonneg (Nat.cast_nonneg _) hh
  have time2 : t (k+2) ≤ T := by
    unfold t
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ht.le
  have step (i : ℕ) : t (i+1) - t i = T / N := by
    unfold t
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_cancel_left]
  have h01 : t k ≤ t (k+1) := sub_nonneg.mp (by rw [step]; exact hh)
  have h12 : t (k+1) ≤ t (k+2) := sub_nonneg.mp (by rw [step (k+1)]; exact hh)
  have span : t (k+2) - t k < δ := by
    change 2 * (T / (N:ℝ)) < δ at hN
    linarith [step k, step (k+1)]
  have err : ∀ r ∈ Icc (t (k+1)) (t (k+2)), ‖G r - (v • g (k+1) + u • g k)‖ ≤ ε := by
    intro r hr
    have close (i : ℕ) (lo : t k ≤ t i) (hi : t i ≤ t (k+1)) : ‖G r - g i‖ ≤ η := by
      change ‖G r - G (t i)‖ ≤ η
      rw [← dist_eq_norm]
      refine (hu r ⟨time0.trans (h01.trans hr.1),hr.2.trans time2⟩ (t i)
        ⟨time0.trans lo,hi.trans (h12.trans time2)⟩ ?_).le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hi.trans hr.1))]
      exact lt_of_le_of_lt (sub_le_sub hr.2 lo) span
    have hsum : v • G r + u • G r = G r := by
      rw [← add_smul, add_comm v u, sum, one_smul]
    rw [show G r - (v • g (k+1) + u • g k) =
        v • (G r - g (k+1)) + u • (G r - g k) by
          rw [smul_sub, smul_sub, sub_add_sub_comm, hsum]]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul]
    apply le_trans _ small
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (close _ h01 le_rfl) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (close _ le_rfl h01) (norm_nonneg _))
  have H := segment y G _ hy (time0.trans h01) time2 h12 err
  rw [step (k+1), mul_comm ε] at H
  exact H

end Arche.Lessons.Astra.AnaStepsComputation4.Local

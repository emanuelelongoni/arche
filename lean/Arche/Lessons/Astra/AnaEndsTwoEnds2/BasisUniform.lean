import Arche.Lessons.Astra.AnaEndsTwoEnds2.Shared
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisUniform
open Filter Shared Finset
open scoped Topology
noncomputable section

variable {P : Coeff} {h : ℕ → ℂ} {g : ℕ → ℝ → ℂ} {M : ℝ → ℝ} {C : ℝ}

private lemma tail (hh : Summable (fun n => ‖h n‖ ^ 2))
    {x : ℝ} (hg : HasSum (fun n => ‖g n x‖ ^ 2) (M x))
    (bd : M x ≤ C) (N : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, ‖h (i+N) * g (i+N) x‖ ≤
      Real.sqrt (∑' i, ‖h (i+N)‖ ^ 2) * Real.sqrt C := by
  simp only [norm_mul]
  apply (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖h (i+N)‖)
    (fun i => ‖g (i+N) x‖)).trans
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · apply Real.sqrt_le_sqrt
    exact ((summable_nat_add_iff N).mpr hh).sum_le_tsum _ (fun i _ => sq_nonneg _)
  · apply Real.sqrt_le_sqrt
    have hsub : ∑ i ∈ s, ‖g (i+N) x‖ ^ 2 =
        ∑ j ∈ s.image (fun i => i+N), ‖g j x‖ ^ 2 := by
      rw [sum_image (fun _ _ _ _ e => Nat.add_right_cancel e)]
    rw [hsub]
    rw [← hg.tsum_eq] at bd
    exact (hg.summable.sum_le_tsum _ (fun i _ => sq_nonneg _)).trans bd

theorem uniform (hh : Summable (fun n => ‖h n‖ ^ 2))
    (hg : ∀ x ∈ P.I, HasSum (fun n => ‖g n x‖ ^ 2) (M x))
    (bd : ∀ x ∈ P.I, M x ≤ C) :
    (∀ x ∈ P.I, Summable (fun n => ‖h n * g n x‖)) ∧
    TendstoUniformlyOn (fun N x => ∑ n ∈ range N, h n * g n x)
      (fun x => ∑' n, h n * g n x) atTop P.I := by
  have ab : ∀ x ∈ P.I, Summable (fun n => ‖h n * g n x‖) := by
    intro x hx
    exact summable_of_sum_le (fun i => norm_nonneg _) (tail hh (hg x hx) (bd x hx) 0)
  refine ⟨ab,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have lim : Tendsto (fun N => Real.sqrt (∑' i, ‖h (i+N)‖ ^ 2) * Real.sqrt C)
      atTop (𝓝 0) := by
    simpa using ((tendsto_sum_nat_add (fun n => ‖h n‖ ^ 2)).sqrt.mul_const (Real.sqrt C))
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with N e
  intro x hx
  rw [dist_eq_norm,← (ab x hx).of_norm.sum_add_tsum_nat_add N,add_sub_cancel_left]
  exact ((norm_tsum_le_tsum_norm (f := fun i => h (i+N) * g (i+N) x) ((summable_nat_add_iff N).mpr (ab x hx))).trans
    (Real.tsum_le_of_sum_le (f := fun i => ‖h (i+N) * g (i+N) x‖) (fun i => norm_nonneg _) (tail hh (hg x hx) (bd x hx) N))).trans_lt e

end
end Arche.Lessons.Astra.AnaEndsTwoEnds2.BasisUniform

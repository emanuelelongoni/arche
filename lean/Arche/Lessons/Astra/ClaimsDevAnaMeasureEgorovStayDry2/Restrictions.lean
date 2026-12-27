import Mathlib
open Set Metric Filter Real
open scoped Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry2.Restrictions

theorem insideAnInterval {g : ℝ → ℝ} {F : Set ℝ} {x a b : ℝ}
    (_hF : IsClosed F) (hg : ContinuousOn g F) (hx : x ∈ Ioo a b) (hs : Ioo a b ⊆ F) :
    ContinuousAt g x := hg.continuousAt (mem_of_superset (Ioo_mem_nhds hx.1 hx.2) hs)

noncomputable def f : ℝ → ℝ := (range (Rat.cast : ℚ → ℝ)).indicator (fun _ => 1)

noncomputable def row (a : ℝ) : Set ℝ := insert 0 (range (fun n : ℕ => a / ((n + 1 : ℕ) : ℝ)))

private lemma fzero : f 0 = 1 :=
  indicator_of_mem (show 0 ∈ range (Rat.cast : ℚ → ℝ) from ⟨0, by simp⟩) _

private lemma bad {s : Set ℝ} (hz : 0 ∈ s)
    (h : ∀ x : ℝ, x ∈ row (√2) → x ∈ Icc 0 1 → x ∈ s) : ¬ ContinuousOn f s := by
  intro hc
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hc 0 hz) 1 one_pos
  have hp : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (√2 / min δ 1)
  let x := √2 / ((n+1 : ℕ) : ℝ)
  have hx : x < min δ 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < ((n+1 : ℕ) : ℝ))).mpr
    push_cast
    nlinarith [(div_lt_iff₀ hp).mp hn]
  have h0 : 0 < x := by unfold x; positivity
  have hm := h x (Or.inr ⟨n,rfl⟩) ⟨h0.le, (lt_min_iff.mp hx).2.le⟩
  have hi : Irrational x := irrational_sqrt_two.div_natCast (Nat.succ_ne_zero n)
  have hf : f x = 0 := indicator_of_notMem hi _
  have he := hd hm (by simpa [Real.dist_eq, abs_of_pos h0] using (lt_min_iff.mp hx).1)
  norm_num [hf, fzero, Real.dist_eq] at he

theorem restrictTheWorst :
    ContinuousOn f (range (Rat.cast : ℚ → ℝ)) ∧
    ContinuousOn f {x | Irrational x} ∧
    ContinuousOn f (row 1) ∧
    ¬ ContinuousOn f (row (√2)) ∧
    ¬ ContinuousOn f (Icc 0 1) := by
  refine ⟨?_, ?_, ?_, bad (mem_insert _ _) (fun _ hx _ => hx),
    bad (left_mem_Icc.mpr zero_le_one) (fun _ _ hx => hx)⟩
  · exact (continuousOn_const (c := (1:ℝ))).congr fun x hx => indicator_of_mem hx _
  · exact (continuousOn_const (c := (0:ℝ))).congr fun x hx =>
      indicator_of_notMem (show x ∉ range (Rat.cast : ℚ → ℝ) from hx) _
  · refine (continuousOn_const (c := (1:ℝ))).congr ?_
    rintro x (rfl | ⟨n,rfl⟩)
    · exact fzero
    · exact indicator_of_mem (show _ ∈ range (Rat.cast : ℚ → ℝ) from
        ⟨1 / ((n+1 : ℕ) : ℚ), by push_cast; rfl⟩) _

end Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry2.Restrictions

import Arche.Lessons.ContinuousFunctions.Discontinuities

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere2.Calm

open Set Filter Topology Arche.Lessons.ContinuousFunctions.Discontinuities

/-- On the two dense sets, the only way for the limits to agree is for g to vanish. -/
private theorem test {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    ContinuousAt ((range ((↑) : ℚ → ℝ)).indicator g) x ↔ g x = 0 := by
  let S := range ((↑) : ℚ → ℝ)
  constructor
  · intro h
    obtain ⟨r, hr, tr⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (𝕜 := ℝ) x)
    obtain ⟨s, hs, ts⟩ := mem_closure_iff_seq_limit.mp (dense_irrational x)
    have h₁ : S.indicator g x = g x := by
      have e : S.indicator g ∘ r = g ∘ r := funext fun n => indicator_of_mem (hr n) _
      have t := h.tendsto.comp tr
      rw [e] at t
      exact tendsto_nhds_unique t (hg.continuousAt.tendsto.comp tr)
    have h₂ : S.indicator g x = 0 := by
      have e : S.indicator g ∘ s = fun _ => 0 :=
        funext fun n => indicator_of_notMem (show s n ∉ S from hs n) _
      have t := h.tendsto.comp ts
      rw [e] at t
      exact tendsto_nhds_unique t tendsto_const_nhds
    exact h₁.symm.trans h₂
  · intro hz
    have e : S.indicator g x = 0 := by simp [indicator, hz]
    apply Metric.continuousAt_iff.mpr
    intro ε he
    obtain ⟨δ, hd, H⟩ := Metric.continuousAt_iff.mp hg.continuousAt ε he
    refine ⟨δ,hd,?_⟩
    intro y hy
    change dist (S.indicator g y) (S.indicator g x) < ε
    rw [e]
    by_cases h : y ∈ S
    · rw [indicator_of_mem h, ← hz]; exact H hy
    · simpa [indicator_of_notMem h] using he

theorem certificate :
    (∀ x : ℝ, ContinuousAt ((range ((↑) : ℚ → ℝ)).indicator (fun y => y)) x ↔ x = 0) ∧
    (¬ ∃ f : ℝ → ℝ, ∀ x, ContinuousAt f x ↔ ∃ q : ℚ, (q : ℝ) = x) ∧
    (∀ x, ContinuousAt popcorn x ↔ Irrational x) ∧
    (∀ x : ℝ, ¬ ContinuousAt ((range ((↑) : ℚ → ℝ)).indicator (fun _ => (1 : ℝ))) x) := by
  refine ⟨test continuous_id, continuitySets.2, continuitySets.1, fun x h => ?_⟩
  exact one_ne_zero ((test continuous_const x).mp h)

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere2.Calm

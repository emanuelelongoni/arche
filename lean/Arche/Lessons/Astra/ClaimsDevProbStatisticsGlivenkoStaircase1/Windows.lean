import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase1.Windows

theorem m1 (F G : ℝ → ℝ) (hf : Monotone F) (hg : Monotone G)
    {s t : ℝ} (h : F t ≤ F s + 1/10)
    (hs : |G s - F s| ≤ 1/100) (ht : |G t - F t| ≤ 1/100) :
    ∀ x ∈ Set.Icc s t, |G x - F x| ≤ 11/100 := by
  intro x hx
  obtain ⟨lo,_⟩ := abs_le.mp hs
  obtain ⟨_,hi⟩ := abs_le.mp ht
  exact abs_le.mpr ⟨by linarith [hg hx.1, hf hx.2], by linarith [hg hx.2, hf hx.1]⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase1.Windows

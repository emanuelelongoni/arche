import Mathlib

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass1.Triple

/-- At a density point of A the complement eventually occupies less than a tenth. -/
private lemma denseWindow {A : Set ℝ} (ha : MeasurableSet A) (hp : 0 < volume A) :
    ∃ c r : ℝ, 0 < r ∧
      volume (Aᶜ ∩ Icc (c-r) (c+r)) ≤ ENNReal.ofReal (2*r/10) := by
  have d := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume ha.compl
  obtain ⟨c, hc, lim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne' (ae_restrict_of_ae d)
  rw [indicator_of_notMem (show c ∉ Aᶜ from not_not.mpr hc)] at lim
  have he := lim.eventually (gt_mem_nhds
    (show 0 < ENNReal.ofReal (1/10) from ENNReal.ofReal_pos.mpr (by norm_num)))
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, small⟩ := (pos.and he).exists
  change 0 < r at hr
  refine ⟨c, r, hr, ?_⟩
  have hv := small.le
  rw [Real.volume_closedBall, ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by norm_num), Real.closedBall_eq_Icc] at hv
  rwa [show 2*r/10 = (1/10)*(2*r) by ring]

/-- Translating the three forbidden sets removes at most three tenths of the window. -/
theorem certificate {A : Set ℝ} (ha : MeasurableSet A) (hp : 0 < volume A) :
    ∃ x t : ℝ, 0 < t ∧ x ∈ A ∧ x+t ∈ A ∧ x+2*t ∈ A := by
  obtain ⟨c, r, hr, h⟩ := denseWindow ha hp
  let t := 2*r/10
  have ht : 0 < t := by unfold t; positivity
  let B := Aᶜ ∩ Icc (c-r) (c+r)
  let shift (s : ℝ) := (fun x => x+s) ⁻¹' B
  have small (s : ℝ) : volume (shift s) ≤ ENNReal.ofReal t := by
    unfold shift
    rw [measure_preimage_add_right]
    exact h
  by_contra no
  have cover : Icc (c-r) (c+r-2*t) ⊆ B ∪ shift t ∪ shift (2*t) := by
    rintro x ⟨hx, hy⟩
    by_cases h0 : x ∈ A
    · by_cases h1 : x+t ∈ A
      · have h2 : x+2*t ∉ A := fun h2 => no ⟨x,t,ht,h0,h1,h2⟩
        exact Or.inr ⟨h2, by linarith, by linarith⟩
      · exact Or.inl (Or.inr ⟨h1, by linarith, by linarith⟩)
    · exact Or.inl (Or.inl ⟨h0, hx, by linarith⟩)
  have bad : volume (Icc (c-r) (c+r-2*t)) ≤
      ENNReal.ofReal t + ENNReal.ofReal t + ENNReal.ofReal t := by
    refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
    exact add_le_add ((measure_union_le _ _).trans (add_le_add h (small t))) (small _)
  rw [Real.volume_Icc, ← ENNReal.ofReal_add ht.le ht.le,
    ← ENNReal.ofReal_add (by positivity) ht.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at bad
  unfold t at bad
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass1.Triple

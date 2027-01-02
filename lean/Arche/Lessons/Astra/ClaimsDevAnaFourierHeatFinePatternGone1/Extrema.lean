import Arche.Lessons.FourierSeries.Heat

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone1.Extrema
open Arche.Lessons.FourierSeries.Heat Set

/-- The initial extreme values exist and bound the whole future solution. -/
theorem extrema (w : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (univ ×ˢ Ici 0))
    (hp : ∀ t, 0 ≤ t → Function.Periodic (fun x => w x t) 1)
    (heat : ∀ t, 0 < t → ∃ g : ℝ → ℝ, ∀ x, HasDerivAt (fun y => w y t) (g x) x ∧
      ∃ b, HasDerivAt g b x ∧ HasDerivAt (w x) b t) :
    ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1,
      ∀ x t, 0 ≤ t → w a 0 ≤ w x t ∧ w x t ≤ w b 0 := by
  have sol : Sol w := ⟨hc,hp,heat⟩
  have c : ContinuousOn (fun x => w x 0) (Icc 0 1) :=
    hc.comp (show ContinuousOn (fun x : ℝ => (x,(0 : ℝ))) (Icc 0 1) by fun_prop)
      (fun _ _ => ⟨trivial,mem_Ici.mpr le_rfl⟩)
  obtain ⟨a,ha,low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) c
  obtain ⟨b,hb,high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) c
  have bounds (y : ℝ) : w a 0 ≤ w y 0 ∧ w y 0 ≤ w b 0 := by
    obtain ⟨z,hz,e⟩ := (hp 0 le_rfl).exists_mem_Ico one_pos y 0
    rw [zero_add] at hz
    change w y 0 = w z 0 at e
    rw [e]
    exact ⟨low ⟨hz.1,hz.2.le⟩,high ⟨hz.1,hz.2.le⟩⟩
  exact ⟨a,ha,b,hb,fun x t ht =>
    ⟨neg_le_neg_iff.mp (maximum (negative sol) (M := -w a 0)
       (fun y => neg_le_neg (bounds y).1) x t ht),
      maximum sol (fun y => (bounds y).2) x t ht⟩⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone1.Extrema

import Mathlib

open MeasureTheory Set

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3.Window

/-- At either endpoint, the window misses at most the deficit of the entire
interval on the occupied side. The other half contributes no volume. -/
theorem bounds (A : Set ℝ) (x w d r : ℝ) (hr : 0 < r) (hw : r ≤ w)
    (h : (volume.real (A ∩ Icc x (x+w)) = w-d ∧ (∀ y ∈ A, x ≤ y)) ∨
      (volume.real (A ∩ Icc (x-w) x) = w-d ∧ (∀ y ∈ A, y ≤ x ∨ x+r ≤ y))) :
    r - d ≤ volume.real (A ∩ Ioo (x-r) (x+r)) ∧ volume.real (A ∩ Ioo (x-r) (x+r)) ≤ r := by
  let B := A ∩ Ioo (x-r) (x+r)
  have lower (S : Set ℝ) (a b : ℝ) (hs : volume.real S = w-d) (hab : b-a = w-r)
      (sub : S ⊆ B ∪ Icc a b) : r-d ≤ volume.real B := by
    have fin : volume B ≠ ⊤ :=
      (measure_mono (show B ⊆ Ioo (x-r) (x+r) from inter_subset_right)).trans_lt
        (by finiteness) |>.ne
    have le := (measureReal_mono (μ := volume) sub).trans (measureReal_union_le _ _)
    rw [hs, Real.volume_real_Icc_of_le (by linarith : a ≤ b), hab] at le
    linarith
  have upper (a b : ℝ) (hab : b-a = r) (sub : B ⊆ Icc a b) : volume.real B ≤ r := by
    have le := measureReal_mono (μ := volume) sub
    rwa [Real.volume_real_Icc_of_le (by linarith : a ≤ b), hab] at le
  rcases h with ⟨hs, side⟩ | ⟨hs, side⟩
  · constructor
    · apply lower _ (x+r) (x+w) hs (by ring)
      rintro y ⟨hy, hxy, hyw⟩
      rcases lt_or_ge y (x+r) with hlt | hge
      · exact Or.inl ⟨hy, by linarith, hlt⟩
      · exact Or.inr ⟨hge, hyw⟩
    · apply upper x (x+r) (by ring)
      rintro y ⟨hy, -, hyx⟩
      exact ⟨side y hy, hyx.le⟩
  · constructor
    · apply lower _ (x-w) (x-r) hs (by ring)
      rintro y ⟨hy, hwy, hyx⟩
      rcases lt_or_ge (x-r) y with hlt | hge
      · exact Or.inl ⟨hy, hlt, by linarith⟩
      · exact Or.inr ⟨hwy, hge⟩
    · apply upper (x-r) x (by ring)
      rintro y ⟨hy, hxy, hyx⟩
      exact ⟨hxy.le, (side y hy).resolve_right (not_le.mpr hyx)⟩

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3.Window

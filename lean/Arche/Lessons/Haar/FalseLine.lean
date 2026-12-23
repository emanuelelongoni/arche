import Mathlib
open scoped Function
open MeasureTheory Set
namespace Arche.Lessons.Haar.FalseLine

/-- top.haar.false-line.witness -/
theorem impossible (P : Measure ℝ) [IsProbabilityMeasure P]
    (inv : ∀ B : Set ℝ, MeasurableSet B → ∀ t : ℝ, P ((fun x => x+t) '' B) = P B) :
    False := by
  let A := fun k : ℤ => Ico (k : ℝ) (k+1)
  let p := P (Ico 0 1)
  have same (k : ℤ) : P (A k) = p := by
    have e : A k = (fun x : ℝ => x+k) '' Ico 0 1 := by
      ext x
      constructor
      · rintro ⟨h,l⟩
        exact ⟨x-k, ⟨by linarith, by linarith⟩, by ring⟩
      · rintro ⟨y, ⟨h,l⟩, rfl⟩
        exact ⟨by linarith, by linarith⟩
    rw [e]
    exact inv _ measurableSet_Ico _
  have cover : ⋃ k, A k = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have dis : Pairwise (Disjoint on A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij ((Int.floor_eq_iff.mpr hi).symm.trans (Int.floor_eq_iff.mpr hj))
  have total : (1 : ENNReal) = ∑' _ : ℤ, p := by
    rw [← show P univ = 1 by simp, ← cover, measure_iUnion dis (fun _ => measurableSet_Ico)]
    exact tsum_congr same
  by_cases h : p = 0
  · simp [h] at total
  · simp [ENNReal.tsum_const_eq_top_of_ne_zero h] at total

end Arche.Lessons.Haar.FalseLine

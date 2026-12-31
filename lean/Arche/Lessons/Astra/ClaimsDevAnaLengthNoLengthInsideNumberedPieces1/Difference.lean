import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces1.Difference

/-- No endpoint convention on the interval is required. -/
lemma hull {I : Set ℝ} (hI : OrdConnected I) (hp : 0 < volume.real I) :
    I ⊆ Icc (sInf I) (sInf I + volume.real I) := by
  have fin : volume I ≠ ∞ := by
    intro h
    simp [Measure.real,h] at hp
  have diam (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) : x - volume.real I ≤ y := by
    have le := measureReal_mono (hI.out hy hx) fin
    rw [Real.volume_real_Icc] at le
    linarith [le_max_left (x-y) 0]
  intro x hx
  have b : BddBelow I := ⟨x - volume.real I,fun y hy => diam x y hx hy⟩
  exact ⟨csInf_le b hx, sub_le_iff_le_add.mp (le_csInf ⟨x,hx⟩ fun y hy => diam x y hx hy)⟩

theorem certificate (A I : Set ℝ) (ha : MeasurableSet A) (hI : OrdConnected I)
    (hp : 0 < volume.real I) (c : ℝ) (_hc : 1/2 < c) (_hc' : c < 1)
    (hd : c * volume.real I < volume.real (A ∩ I)) (t : ℝ)
    (ht : |t| < (2*c - 1) * volume.real I) :
    ∃ x ∈ A ∩ I, ∃ y ∈ A ∩ I, x - y = t := by
  let B := A ∩ I
  let T := (fun x : ℝ => x + t) ⁻¹' B
  have equal : volume T = volume B := measure_preimage_add_right volume t B
  have fin : volume B ≠ ∞ := by
    exact ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne
      (measure_mono (inter_subset_right.trans (hull hI hp)))
  have mt : MeasurableSet T := (ha.inter hI.measurableSet).preimage (by fun_prop)
  let l := sInf I + min 0 (-t)
  let r := sInf I + volume.real I + max 0 (-t)
  have cover : B ∪ T ⊆ Icc l r := by
    intro x hx
    unfold l r
    rcases hx with h|h
    · obtain ⟨a,b⟩ := hull hI hp h.2
      constructor <;> linarith [min_le_left (0:ℝ) (-t),le_max_left (0:ℝ) (-t)]
    · change x+t ∈ A ∩ I at h
      obtain ⟨a,b⟩ := hull hI hp h.2
      constructor <;> linarith [min_le_right (0:ℝ) (-t),le_max_right (0:ℝ) (-t)]
  have span : r-l = volume.real I + |t| := by
    unfold l r
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h,min_eq_right (by linarith),max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos h,min_eq_left (by linarith),max_eq_right (by linarith)]
      ring
  by_contra bad
  have dis : Disjoint B T := disjoint_left.mpr fun y hy h => bad ⟨y+t,h,y,hy,by ring⟩
  have bound := measureReal_mono (μ := volume) cover isCompact_Icc.measure_lt_top.ne
  have eq : volume.real T = volume.real B := congrArg ENNReal.toReal equal
  rw [measureReal_union dis mt fin (equal.trans_ne fin),eq,
    Real.volume_real_Icc_of_le (by linarith [abs_nonneg t]),span] at bound
  change c * volume.real I < volume.real B at hd
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaLengthNoLengthInsideNumberedPieces1.Difference

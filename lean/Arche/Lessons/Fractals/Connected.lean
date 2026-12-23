import Mathlib.Topology.MetricSpace.HausdorffDimension

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Fractals.Connected
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem lengthBound {L : ℝ} {S : Set ℝ} (h : Icc 0 L ⊆ S) :
    ENNReal.ofReal L ≤ μH[1] S := by
  rw [hausdorffMeasure_apply]
  refine le_iSup_of_le 1 (le_iSup_of_le zero_lt_one ?_)
  refine le_iInf fun U => le_iInf fun cover => le_iInf fun _ => ?_
  have len : ENNReal.ofReal L = volume (Icc 0 L) := by simp
  rw [len]
  refine (measure_mono (h.trans cover)).trans ((measure_iUnion_le _).trans
    (tsum_le_tsum fun i => ?_))
  rcases (U i).eq_empty_or_nonempty with hi | hi
  · simp [hi]
  · simpa [hi] using Real.volume_le_diam (U i)

/-- Steps 1 and 2. Project onto distances from x. -/
theorem distanceBound {E : Set X} (hE : IsConnected E) {x y : X}
    (hx : x ∈ E) (hy : y ∈ E) : edist x y ≤ μH[1] E := by
  let f := fun z => dist x z
  have lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simpa [f, Real.dist_eq, dist_comm x] using abs_dist_sub_le a b x
  have interval := hE.isPreconnected.image f lip.continuous.continuousOn
  have h0 : 0 ∈ f '' E := ⟨x, hx, dist_self x⟩
  have step1 := lengthBound (interval.Icc_subset h0 (show dist x y ∈ f '' E from ⟨y, hy, rfl⟩))
  have step2 : μH[1] (f '' E) ≤ μH[1] E := by
    simpa using lip.hausdorffMeasure_image_le (d := 1) zero_le_one E
  rw [edist_dist]
  exact step1.trans step2

/-- The conclusion. Every connected subset is subsingleton. -/
theorem smallDimension {E : Set X} (h : dimH E < 1) {S : Set X}
    (hs : S ⊆ E) (hc : IsConnected S) : S.Subsingleton := by
  have null : μH[1] E = 0 := by
    simpa using hausdorffMeasure_of_dimH_lt (s := E) (d := 1) (by simpa using h)
  intro x hx y hy
  exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp
    ((distanceBound hc hx hy).trans ((measure_mono hs).trans_eq null)))

/-- x.ana.fractals.connected.solution. Both parts. -/
theorem connected :
    (∀ E : Set X, IsConnected E → ∀ x ∈ E, ∀ y ∈ E, edist x y ≤ μH[1] E) ∧
    (∀ E : Set X, dimH E < 1 → ∀ S ⊆ E, IsConnected S → S.Subsingleton) :=
  ⟨fun _ hE _ hx _ hy => distanceBound hE hx hy, fun _ h _ hs hc => smallDimension h hs hc⟩

end
end Arche.Lessons.Fractals.Connected

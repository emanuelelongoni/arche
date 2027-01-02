import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.AnaLengthAnalysis1.Metric

open MeasureTheory Set _root_.Metric Filter Topology
open scoped ENNReal
noncomputable section

variable {X : Type*} [MetricSpace X] {μ : OuterMeasure X}

lemma metric_of_gap
    (add : ∀ E G : Set X, (∃ η : ℝ, 0 < η ∧ ∀ x ∈ E, ∀ y ∈ G, η ≤ dist x y) →
      μ (E ∪ G) = μ E + μ G) : μ.IsMetric := by
  rintro E G ⟨r, hr, h⟩
  obtain ⟨η, _, pos, lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hr)
  refine add E G ⟨η, ENNReal.ofReal_pos.mp pos, fun x hx y hy => ?_⟩
  rw [dist_edist, ← ENNReal.ofReal_le_iff_le_toReal (edist_ne_top _ _)]
  exact lt.le.trans (h x hx y hy)

/-- Index the outer layers from zero, at distances 1, 1/2, 1/3, ... -/
def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma positive (n : ℕ) : 0 < radius n := by unfold radius; positivity

lemma decreasing : StrictAnti radius := by
  intro i j h
  unfold radius
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ h)

def layer (T A : Set X) (n : ℕ) := {x ∈ T | radius n ≤ infDist x A}
def band (T A : Set X) (k : ℕ) := layer T A (k+1) \ layer T A k

variable (T A : Set X)

lemma separated {i j : ℕ} (h : i+1 < j) : AreSeparated (band T A i) (band T A j) := by
  have pos := sub_pos.mpr (decreasing h)
  refine ⟨ENNReal.ofReal (radius (i+1) - radius j), (ENNReal.ofReal_pos.mpr pos).ne',
    fun x hx y hy => ?_⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have upper : infDist y A < radius j := lt_of_not_ge fun g => hy.2 ⟨hy.1.1,g⟩
  linarith only [hx.1.2, upper, infDist_le_infDist_add_dist (x := x) (y := y) (s := A)]

/-- Each parity of ring indices gives a separated family. -/
lemma parity (hm : μ.IsMetric) (r : ℕ) :
    (∑' i : ℕ, μ (band T A (2*i+r))) ≤ μ T := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  let B (i : ℕ) := band T A (2*i+r)
  have gaps : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, i ≠ j → AreSeparated (B i) (B j) := by
    intro i _ j _ hij
    rcases hij.lt_or_gt with h|h
    · exact separated T A (i := 2*i+r) (j := 2*j+r) (by omega)
    · exact (separated T A (i := 2*j+r) (j := 2*i+r) (by omega)).symm
  rw [← hm.finset_iUnion_of_pairwise_separated gaps]
  exact μ.mono (iUnion_subset fun _ => iUnion_subset fun _ _ h => h.1.1)

lemma rings (hm : μ.IsMetric) :
    (∑' k : ℕ, μ (band T A k)) ≤ 2 * μ T := by
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable, two_mul]
  exact add_le_add (by simpa using parity T A hm 0) (parity T A hm 1)

/-- The finite total of the rings makes the discarded tail tend to zero.
The outer-measure union lemma bounds that tail by the shifted series. -/
lemma approach (hm : μ.IsMetric) (ht : μ T ≠ ∞) (ha : IsClosed A) (ne : A.Nonempty) :
    Tendsto (fun n => μ (layer T A n)) atTop (𝓝 (μ (T \ A))) := by
  have all : (⋃ n, layer T A n) = T \ A := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hx,hd⟩
      exact ⟨hx,(ha.notMem_iff_infDist_pos ne).mpr ((positive n).trans_le hd)⟩
    · rintro ⟨hx,hout⟩
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt ((ha.notMem_iff_infDist_pos ne).mp hout)
      exact ⟨n,hx,hn.le⟩
  have mono : Monotone (layer T A) := fun _ _ h _ hx => ⟨hx.1,(decreasing.antitone h).trans hx.2⟩
  have fin : (∑' k : ℕ, μ (band T A k)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ht) (rings T A hm)
  rw [← all, μ.iUnion_nat_of_monotone_of_tsum_ne_top (fun n => mono n.le_succ) fin]
  exact tendsto_atTop_iSup (fun _ _ h => μ.mono (mono h))

lemma closed_cut (hm : μ.IsMetric) (ha : IsClosed A) :
    μ (T ∩ A) + μ (T \ A) ≤ μ T := by
  rcases A.eq_empty_or_nonempty with rfl|ne
  · simp
  by_cases ht : μ T = ∞
  · rw [ht]; exact le_top
  apply le_of_tendsto ((approach T A hm ht ha ne).const_add (μ (T ∩ A)))
  refine Eventually.of_forall fun n => ?_
  have gap : AreSeparated (layer T A n) (T ∩ A) := by
    refine ⟨ENNReal.ofReal (radius n), (ENNReal.ofReal_pos.mpr (positive n)).ne',
      fun x hx y hy => ?_⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hx.2.trans (infDist_le_dist_of_mem hy.2))
  change μ (T ∩ A) + μ (layer T A n) ≤ μ T
  rw [← hm _ _ gap.symm]
  exact μ.mono (union_subset inter_subset_left (fun _ hx => hx.1))

lemma borel_cut (hm : μ.IsMetric) : borel X ≤ μ.caratheodory := by
  rw [borel_eq_generateFrom_isClosed]
  exact MeasurableSpace.generateFrom_le fun A ha =>
    μ.isCaratheodory_iff_le.mpr fun T => closed_cut T A hm ha

/-- ana.length.metric.proof, the splitting identity and the measure on the Borel sets. -/
theorem metric (μ : OuterMeasure X)
    (add : ∀ E G : Set X, (∃ η : ℝ, 0 < η ∧ ∀ x ∈ E, ∀ y ∈ G, η ≤ dist x y) →
      μ (E ∪ G) = μ E + μ G) :
    (∀ A : Set X, MeasurableSet[borel X] A → ∀ T, μ T = μ (T ∩ A) + μ (T \ A)) ∧
    ∃ ν : @Measure X (borel X), ∀ A : Set X, MeasurableSet[borel X] A → ν A = μ A := by
  let _ : MeasurableSpace X := borel X
  have h := borel_cut (metric_of_gap add)
  exact ⟨fun _ ha => μ.isCaratheodory_iff.mp (h _ ha),
    μ.toMeasure h, fun _ ha => toMeasure_apply μ h ha⟩

/-- Applying the ring argument to the Hausdorff outer measure, including s = 0. -/
theorem hausdorff (d : ℕ) (s : ℝ) (_hs : 0 ≤ s)
    (A : Set (EuclideanSpace ℝ (Fin d))) (ha : MeasurableSet A) (T : Set (EuclideanSpace ℝ (Fin d))) :
    μH[s] T = μH[s] (T ∩ A) + μH[s] (T \ A) := by
  let m := (μH[s] : Measure (EuclideanSpace ℝ (Fin d))).toOuterMeasure
  have hm : m.IsMetric := by
    unfold m Measure.hausdorffMeasure
    rw [Measure.mkMetric_toOuterMeasure]
    exact OuterMeasure.mkMetric'_isMetric _
  have hb : MeasurableSet[borel (EuclideanSpace ℝ (Fin d))] A := by
    rwa [← BorelSpace.measurable_eq]
  exact m.isCaratheodory_iff.mp (borel_cut hm _ hb) T

theorem certificate (μ : OuterMeasure X)
    (add : ∀ E G : Set X, (∃ η : ℝ, 0 < η ∧ ∀ x ∈ E, ∀ y ∈ G, η ≤ dist x y) →
      μ (E ∪ G) = μ E + μ G) :
    (∀ A : Set X, MeasurableSet[borel X] A → ∀ T, μ T = μ (T ∩ A) + μ (T \ A)) ∧
    (∃ ν : @Measure X (borel X), ∀ A : Set X, MeasurableSet[borel X] A → ν A = μ A) ∧
    ∀ (d : ℕ) (s : ℝ), 0 ≤ s → ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      ∀ T, μH[s] T = μH[s] (T ∩ A) + μH[s] (T \ A) := by
  obtain ⟨cut,measure⟩ := metric μ add
  exact ⟨cut, measure, hausdorff⟩

end
end Arche.Lessons.Astra.AnaLengthAnalysis1.Metric

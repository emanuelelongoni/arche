import Arche.Lessons.Fractals.Mass
import Mathlib

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies2.Mass

theorem spreadTooWell {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E)
    (hd : dimH E = 1) :
    ¬ ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)), μ E = 1 ∧
      ∀ U, IsClosed U → ediam U ≤ 1 → μ U ≤ 100 * ediam U ^ ((3:ℝ)/2) := by
  rintro ⟨μ, hμ, hg⟩
  have h := Arche.Lessons.Fractals.Mass.mass μ hE (by simp [hμ]) (by simp [hμ])
    (3/2) 100 (by norm_num) 1 (by norm_num) (by simpa using hg)
  have hh := h.2.2
  rw [hd, ← ENNReal.coe_one, ENNReal.coe_le_coe] at hh
  have hr := NNReal.coe_le_coe.mpr hh
  norm_num at hr

def Covered (E : Set ℝ) : Prop :=
  ∀ n : ℕ, ∃ a : Fin (2^n) → ℝ, E ⊆ ⋃ i, Icc (a i) (a i + 1 / 4^n)

private lemma upper {E : Set ℝ} (hc : Covered E) :
    μH[(1:ℝ)/2] E ≤ 1 ∧ dimH E ≤ (1:ℝ≥0∞)/2 := by
  choose a h using hc
  let t (n : ℕ) (i : Fin (2^n)) := Icc (a n i) (a n i + 1 / 4^n)
  have diam (n : ℕ) (i : Fin (2^n)) : ediam (t n i) = ((4:ℝ≥0∞)⁻¹)^n := by
    rw [show t n i = _ from rfl, Real.ediam_Icc, add_sub_cancel_left,
      one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.inv_pow]
    norm_num
  have hb : μH[(1:ℝ)/2] E ≤ 1 := by
    refine (hausdorffMeasure_le_liminf_sum _ E _
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (4:ℝ≥0∞)⁻¹ < 1 by rw [ENNReal.inv_lt_one]; norm_num))
      t (Eventually.of_forall fun n i => (diam n i).le) (Eventually.of_forall h)).trans ?_
    refine liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => ?_))
    have cost : (((4:ℝ≥0∞)⁻¹)^n)^((1:ℝ)/2) = ((2:ℝ≥0∞)^n)⁻¹ := by
      have hs : (4:ℝ≥0∞) = 2^2 := by norm_num
      rw [hs, ENNReal.inv_pow, pow_right_comm, one_div, ← ENNReal.inv_pow]
      simpa using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) (((2:ℝ≥0∞)^n)⁻¹)
    simp only [diam, cost, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (ENNReal.mul_inv_cancel (by positivity) (by finiteness)).le
  refine ⟨hb, ?_⟩
  have hn : μH[((1/2 : ℝ≥0) : ℝ)] E ≠ ∞ := by
    simpa using (hb.trans_lt ENNReal.one_lt_top).ne
  simpa [ENNReal.coe_div (show (2 : ℝ≥0) ≠ 0 by norm_num)] using dimH_le_of_hausdorffMeasure_ne_top hn

theorem whichBound :
    (∀ E : Set ℝ, Covered E → μH[(1:ℝ)/2] E ≤ 1 ∧ dimH E ≤ (1:ℝ≥0∞)/2) ∧
    (∀ E : Set ℝ, MeasurableSet E → ∀ μ : Measure ℝ, μ E = 1 →
      (∀ U, IsClosed U → ediam U ≤ 1 → μ U ≤ 7 * ediam U ^ ((1:ℝ)/2)) →
      (1:ℝ≥0∞)/2 ≤ dimH E) ∧
    (∃ E : Set ℝ, MeasurableSet E ∧ Covered E ∧ (∃ μ : Measure ℝ, μ E = 1) ∧
      dimH E = 0 ∧ dimH E < (1:ℝ≥0∞)/2) ∧
    (∃ E : Set ℝ, MeasurableSet E ∧ (∀ a b : ℝ, a < b → ∃ x ∈ E, a < x ∧ x < b) ∧
      dimH E = 0 ∧ dimH E < (1:ℝ≥0∞)/2) := by
  have hp : (0:ℝ≥0∞) < 1/2 := ENNReal.div_pos one_ne_zero (by finiteness)
  refine ⟨fun _ => upper, ?_, ?_, ?_⟩
  · intro E hE μ hμ hg
    have h := Arche.Lessons.Fractals.Mass.mass μ hE (by simp [hμ]) (by simp [hμ])
      (1/2) 7 (by norm_num) 1 (by norm_num) (by simpa using hg)
    simpa [ENNReal.coe_div (show (2 : ℝ≥0) ≠ 0 by norm_num)] using h.2.2
  · refine ⟨{0}, measurableSet_singleton _, ?_, ⟨Measure.dirac 0, by simp⟩,
      dimH_singleton _, by simpa using hp⟩
    intro n
    refine ⟨fun _ => 0, singleton_subset_iff.mpr ?_⟩
    exact mem_iUnion.mpr ⟨⟨0, by positivity⟩, le_rfl, by simp; positivity⟩
  · have h := countable_range (fun q : ℚ => (q : ℝ))
    refine ⟨_, h.measurableSet, ?_, h.dimH_zero, h.dimH_zero.trans_lt hp⟩
    intro a b hab
    obtain ⟨q, hq⟩ := exists_rat_btwn hab
    exact ⟨_, mem_range_self q, hq⟩

end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies2.Mass

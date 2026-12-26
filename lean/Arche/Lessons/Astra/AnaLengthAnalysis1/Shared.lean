import Mathlib

namespace Arche.Lessons.Astra.AnaLengthAnalysis1.Shared
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : OuterMeasure X)

def Outside (A : Set X) := ∀ ε : ℝ≥0∞, 0 < ε →
  ∃ O, A ⊆ O ∧ IsOpen O ∧ μ (O \ A) < ε
def Inside (A : Set X) := ∀ ε : ℝ≥0∞, 0 < ε →
  ∃ K, K ⊆ A ∧ IsClosed K ∧ μ (A \ K) < ε
def Sandwich (A : Set X) := ∃ B C, MeasurableSet B ∧ MeasurableSet C ∧
  B ⊆ A ∧ A ⊆ C ∧ μ (C \ B) = 0

lemma openHull {A : Set X} (h : Outside μ A) :
    ∃ C, MeasurableSet C ∧ A ⊆ C ∧ μ (C \ A) = 0 := by
  choose O sub op cost using fun n : ℕ => h (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.mpr (by simp))
  refine ⟨⋂ n, O n, MeasurableSet.iInter fun i => (op i).measurableSet, subset_iInter sub, ?_⟩
  by_contra hn
  obtain ⟨n,lt⟩ := ENNReal.exists_inv_nat_lt hn
  exact (not_lt_of_ge (measure_mono (μ := μ) (sdiff_subset_sdiff_left (iInter_subset O n)))
    ((cost n).trans lt))

lemma innerHull {A : Set X} (h : Inside μ A) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ μ (A \ B) = 0 := by
  choose K sub cl cost using fun n : ℕ => h (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.mpr (by simp))
  refine ⟨⋃ n, K n, MeasurableSet.iUnion fun i => (cl i).measurableSet, iUnion_subset sub, ?_⟩
  by_contra hn
  obtain ⟨n,lt⟩ := ENNReal.exists_inv_nat_lt hn
  exact (not_lt_of_ge (measure_mono (μ := μ) (sdiff_subset_sdiff_right (subset_iUnion K n)))
    ((cost n).trans lt))

theorem regularity (borelCuts : ∀ s, MeasurableSet s → μ.IsCaratheodory s)
    (exhaust : ℕ → Set X) (meas : ∀ i, MeasurableSet (exhaust i))
    (fin : ∀ i, μ (exhaust i) ≠ ∞) (all : ⋃ i, exhaust i = univ)
    (approx : ∀ A, μ A ≠ ∞ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ O, A ⊆ O ∧ IsOpen O ∧ μ O < μ A + ε) (A : Set X) :
    (μ.IsCaratheodory A ↔ Outside μ A) ∧ (μ.IsCaratheodory A ↔ Inside μ A) ∧
    (μ.IsCaratheodory A ↔ Sandwich μ A) := by
  have outside : ∀ D, μ.IsCaratheodory D → Outside μ D := by
    intro D hd ε he
    obtain ⟨δ,pos,small⟩ := ENNReal.exists_pos_sum_of_countable' he.ne' ℕ
    let s (n) := D ∩ exhaust n
    have H (n) : ∃ U, s n ⊆ U ∧ IsOpen U ∧ μ (U \ s n) < δ n := by
      have f : μ (s n) ≠ ∞ := ((measure_mono (μ := μ) inter_subset_right).trans_lt
        (lt_top_iff_ne_top.mpr (fin n))).ne
      obtain ⟨U,sub,op,cost⟩ := approx (s n) f (δ n) (pos n)
      refine ⟨U,sub,op,?_⟩
      rw [μ.isCaratheodory_inter hd (borelCuts _ (meas n)) U,
        inter_eq_self_of_subset_right sub] at cost
      exact lt_of_not_ge fun h => cost.not_ge (add_le_add_right h _)
    choose U sub op cost using H
    refine ⟨⋃ n, U n, ?_, isOpen_iUnion op, ?_⟩
    · simpa only [s, ← inter_iUnion,all, inter_univ] using iUnion_mono sub
    rw [iUnion_sdiff]
    refine lt_of_le_of_lt (measure_iUnion_le _) (lt_of_le_of_lt ?_ small)
    exact tsum_le_tsum fun i => (measure_mono (sdiff_subset_sdiff_right
      (show s i ⊆ D from inter_subset_left))).trans (cost i).le
  have inside (h : μ.IsCaratheodory A) : Inside μ A := by
    intro ε he
    obtain ⟨O,sub,op,cost⟩ := outside _ (μ.isCaratheodory_compl h) ε he
    refine ⟨Oᶜ,by tauto_set,op.isClosed_compl,?_⟩
    rwa [show A \ Oᶜ = O \ Aᶜ by tauto_set]
  have fromBelow (B : Set X) (m : MeasurableSet B) (sub : B ⊆ A) (z : μ (A \ B) = 0) :
      μ.IsCaratheodory A := by
    have r := μ.isCaratheodory_union (borelCuts B m) (μ.isCaratheodory_of_measure_eq_zero z)
    rwa [show B ∪ (A \ B) = A by tauto_set] at r
  refine ⟨⟨outside A,?_⟩,⟨inside,?_⟩,⟨?_,?_⟩⟩
  · intro h
    obtain ⟨C,m,sub,z⟩ := openHull μ h
    have r := μ.isCaratheodory_sdiff (borelCuts C m) (μ.isCaratheodory_of_measure_eq_zero z)
    rwa [show C \ (C \ A) = A by tauto_set] at r
  · intro h
    obtain ⟨B,m,sub,z⟩ := innerHull μ h
    exact fromBelow B m sub z
  · intro h
    obtain ⟨C,mc,ac,zc⟩ := openHull μ (outside A h)
    obtain ⟨B,mb,ba,zb⟩ := innerHull μ (inside h)
    exact ⟨B,C,mb,mc,ba,ac,measure_mono_null (by tauto_set) (measure_union_null zc zb)⟩
  · rintro ⟨B,C,mb,_,ba,ac,z⟩
    exact fromBelow B mb ba (measure_mono_null (sdiff_subset_sdiff_left ac) z)
end
end Arche.Lessons.Astra.AnaLengthAnalysis1.Shared

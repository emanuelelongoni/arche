import Arche.Lessons.Astra.ClaimsAveragesSettle1.Pointer

namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Median

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma mass (s : Set ℝ) (hs : MeasurableSet s) {a b : ℝ}
    (he : arctan '' s = Ioo a b) (h : π / 2 < b - a) :
    1/2 < (cauchyMeasure 0 1).real s := by
  rw [Measure.real, Pointer.cauchy_mass s hs, he, Real.volume_Ioo, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith [pi_pos]),
    ← div_eq_inv_mul, lt_div_iff₀ pi_pos]
  linarith

private lemma majorities (e : ℝ) (he : 0 < e) :
    1/2 < (cauchyMeasure 0 1).real (Iio e) ∧ 1/2 < (cauchyMeasure 0 1).real (Ioi (-e)) := by
  have hp : 0 < arctan e := by simpa using arctan_strictMono he
  constructor
  · apply mass _ measurableSet_Iio (a := -(π/2)) (b := arctan e) _ (by linarith)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(arctan_mem_Ioo x).1, arctan_strictMono hx⟩
    · intro hy
      obtain ⟨x, rfl⟩ := (show y ∈ range arctan by
        rw [range_arctan]; exact ⟨hy.1, hy.2.trans (arctan_mem_Ioo e).2⟩)
      exact ⟨x, arctan_lt_arctan_iff.mp hy.2, rfl⟩
  · apply mass _ measurableSet_Ioi (a := arctan (-e)) (b := π/2) _ (by rw [arctan_neg]; linarith)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨arctan_strictMono hx, (arctan_mem_Ioo x).2⟩
    · intro hy
      obtain ⟨x, rfl⟩ := (show y ∈ range arctan by
        rw [range_arctan]; exact ⟨(arctan_mem_Ioo (-e)).1.trans hy.1, hy.2⟩)
      exact ⟨x, arctan_lt_arctan_iff.mp hy.1, rfl⟩

open scoped Classical in
noncomputable def count (x : ℕ → ℝ) (n : ℕ) (s : Set ℝ) := ((Finset.range n).filter fun i => x i ∈ s).card

def IsMedian (x : ℕ → ℝ) (n : ℕ) (m : ℝ) : Prop :=
  2 * count x n (Iio m) ≤ n ∧ 2 * count x n (Ioi m) ≤ n

private lemma mono (x : ℕ → ℝ) (n : ℕ) {s t : Set ℝ} (h : s ⊆ t) :
    count x n s ≤ count x n t := by
  classical
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun i _ => h (a := x i))

private lemma majority (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hd : ∀ i, P.map (X i) = cauchyMeasure 0 1)
    (s : Set ℝ) (hs : MeasurableSet s) (hp : 1/2 < (cauchyMeasure 0 1).real s) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, n < 2 * count (fun i => X i ω) n s := by
  classical
  let g := s.indicator (1 : ℝ → ℝ)
  have mg : Measurable g := measurable_const.indicator hs
  have id (i) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hd i).trans (hd 0).symm⟩
  have ig : Integrable g (P.map (X 0)) := (integrable_const (1 : ℝ)).indicator hs
  have sl := strong_law_ae_real (fun i => g ∘ X i) (ig.comp_measurable (hm 0))
    (fun i j hij => (hi.indepFun hij).comp mg mg) (fun i => (id i).comp mg)
  have mean : (∫ ω, (g ∘ X 0) ω ∂P) = (cauchyMeasure 0 1).real s := by
    simp only [Function.comp_apply]
    rw [← integral_map (hm 0).aemeasurable mg.aestronglyMeasurable, hd]
    exact integral_indicator_one hs
  rw [mean] at sl
  filter_upwards [sl] with ω hw
  filter_upwards [eventually_gt_atTop 0, hw.eventually (lt_mem_nhds hp)] with n hn h
  have eq : (∑ i ∈ Finset.range n, (g ∘ X i) ω) = (count (fun i => X i ω) n s : ℝ) := by
    simp [count, g, Set.indicator]
  change 1/2 < (∑ i ∈ Finset.range n, (g ∘ X i) ω) / (n : ℝ) at h
  rw [eq, lt_div_iff₀ (by positivity)] at h
  have h' : (n : ℝ) < 2 * (count (fun i => X i ω) n s : ℝ) := by linarith
  exact_mod_cast h'

theorem certificate (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hd : ∀ i, P.map (X i) = cauchyMeasure 0 1) :
    ∀ᵐ ω ∂P, ∀ m : ℕ → ℝ, (∀ n, 0 < n → IsMedian (fun i => X i ω) n (m n)) →
      Tendsto m atTop (𝓝 0) := by
  let e (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have h (k : ℕ) := majorities (e k) (by unfold e; positivity)
  filter_upwards [ae_all_iff.mpr (fun k => majority X hm hi hd _ measurableSet_Iio (h k).1),
    ae_all_iff.mpr (fun k => majority X hm hi hd _ measurableSet_Ioi (h k).2)] with ω hl hr
  intro m med
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk⟩ := (he.eventually (gt_mem_nhds hδ)).exists
  filter_upwards [hl k, hr k, eventually_gt_atTop 0] with n h₁ h₂ hn
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · by_contra! hbad
    have hle := mono (fun i => X i ω) n (Ioi_subset_Ioi (hbad.trans (neg_le_neg hk.le)))
    exact (not_le.mpr h₂) ((Nat.mul_le_mul_left 2 hle).trans (med n hn).2)
  · by_contra! hbad
    have hle := mono (fun i => X i ω) n (Iio_subset_Iio (hk.le.trans hbad))
    exact (not_le.mpr h₁) ((Nat.mul_le_mul_left 2 hle).trans (med n hn).1)

end Arche.Lessons.Astra.ClaimsAveragesSettle1.Median

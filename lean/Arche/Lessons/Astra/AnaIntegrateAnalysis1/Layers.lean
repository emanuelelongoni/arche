import Mathlib

namespace Arche.Lessons.Astra.AnaIntegrateAnalysis1.Layers
open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

noncomputable def tail (f : X → ℝ≥0∞) (t : ℝ) := μ {x | ENNReal.ofReal t < f x}

lemma tail_meas (f : X → ℝ≥0∞) : Measurable (tail μ f) := by
  apply Antitone.measurable
  intro a b hab
  exact measure_mono fun x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hx

lemma strip (c : ℝ≥0∞) (s : Set X) (hs : MeasurableSet s) :
    (∫⁻ x, s.indicator (fun _ => c) x ∂μ) =
      ∫⁻ t in Ici (0:ℝ), tail μ (s.indicator fun _ => c) t := by
  let I := {t : ℝ | ENNReal.ofReal t < c}
  have eq (t : ℝ) : tail μ (s.indicator fun _ => c) t = I.indicator (fun _ => μ s) t := by
    by_cases h : ENNReal.ofReal t < c
    · rw [indicator_of_mem (show t ∈ I from h), tail]
      congr 1
      ext x
      by_cases hx : x ∈ s <;> simp [hx,h]
    · rw [indicator_of_notMem (show t ∉ I from h), tail]
      have e : {x | ENNReal.ofReal t < s.indicator (fun _ => c) x} = ∅ := by
        ext x
        by_cases hx : x ∈ s <;> simp [hx,h]
      rw [e,measure_empty]
  have hi : MeasurableSet I := measurableSet_lt (measurable_id.ennreal_ofReal) measurable_const
  have size : volume (I ∩ Ici (0:ℝ)) = c := by
    by_cases hc : c = ∞
    · simp [I,hc]
    · have e : I ∩ Ici (0:ℝ) = Ico 0 c.toReal := by
        ext t
        by_cases ht : 0 ≤ t
        · simp [I,ht,ENNReal.ofReal_lt_iff_lt_toReal ht hc]
        · simp [I,ht]
      rw [e, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal hc]
  simp_rw [eq]
  rw [lintegral_indicator_const hs, lintegral_indicator_const hi, Measure.restrict_apply hi,
    size, mul_comm]

lemma formula {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = ∫⁻ t in Ici (0:ℝ), tail μ f t := by
  refine Measurable.ennreal_induction (motive := fun g => (∫⁻ x, g x ∂μ) = ∫⁻ t in Ici (0:ℝ), tail μ g t) ?_ ?_ ?_ hf
  · exact fun c _ hs => strip μ c _ hs
  · intro f g hd hf hg ih ik
    have e (t : ℝ) : tail μ (f+g) t = tail μ f t + tail μ g t := by
      have split (x : X) : f x = 0 ∨ g x = 0 :=
        or_iff_not_imp_left.mpr fun h => by
          by_contra h'
          exact disjoint_left.mp hd h h'
      unfold tail
      rw [← measure_union _ (measurableSet_lt measurable_const hg)]
      · congr 1
        ext x
        rcases split x with h|h <;> simp [h]
      · refine disjoint_left.mpr fun x hx hy => ?_
        rcases split x with h|h
        · exact (not_lt_of_ge (h.le.trans bot_le)) hx
        · exact (not_lt_of_ge (h.le.trans bot_le)) hy
    simp_rw [e, Pi.add_apply]
    rw [lintegral_add_left hf, ih, ik, lintegral_add_left (tail_meas μ f)]
  · intro f hf hm ih
    have inc (t : ℝ) : Monotone (fun n => {x | ENNReal.ofReal t < f n x}) :=
      fun _ _ hab x h => lt_of_lt_of_le h (hm hab x)
    have e (t : ℝ) : tail μ (fun x => ⨆ n, f n x) t = ⨆ n, tail μ (f n) t := by
      unfold tail
      rw [← (inc t).measure_iUnion]
      congr 1
      ext
      simp [lt_iSup_iff]
    simp_rw [e]
    rw [lintegral_iSup hf hm, lintegral_iSup (fun n => tail_meas μ (f n))
      (fun a b hab t => measure_mono (inc t hab))]
    exact iSup_congr ih

theorem layers {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (tail μ f) ∧
    (∫⁻ x, f x ∂μ) = (∫⁻ t in Ici (0:ℝ), tail μ f t) ∧
    ((∀ x, f x = ∞ ∨ ∃ n : ℕ, f x = n) →
      (∫⁻ x, f x ∂μ) = ∑' n : ℕ, μ {x | (n:ℝ≥0∞)+1 ≤ f x}) := by
  refine ⟨tail_meas μ f, formula μ hf, fun whole => ?_⟩
  let I (n : ℕ) := Ico (n:ℝ) (n+1)
  have cover : Ici (0:ℝ) = ⋃ n, I n := by
    ext x
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨⌊x⌋₊, Nat.floor_le h, Nat.lt_floor_add_one _⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact (Nat.cast_nonneg n).trans hn.1
  have hd : Pairwise (Disjoint on I) := by
    intro n m h
    apply disjoint_left.mpr
    rintro x ⟨a,b⟩ ⟨c,d⟩
    rcases lt_or_gt_of_ne h with l|l
    · exact (not_lt_of_ge (show (n:ℝ)+1 ≤ m by exact_mod_cast l)) (c.trans_lt b)
    · exact (not_lt_of_ge (show (m:ℝ)+1 ≤ n by exact_mod_cast l)) (a.trans_lt d)
  rw [formula μ hf, cover, lintegral_iUnion (fun _ => measurableSet_Ico) hd]
  refine tsum_congr fun n => ?_
  have eq : EqOn (tail μ f) (fun _ => μ {x | (n:ℝ≥0∞)+1 ≤ f x}) (I n) := by
    intro t ht
    have low := ENNReal.ofReal_le_ofReal ht.1
    have high := ENNReal.ofReal_lt_ofReal_iff (show (0:ℝ) < n+1 by positivity) |>.mpr ht.2
    rw [ENNReal.ofReal_natCast] at low
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at high
    unfold tail
    congr 1
    ext x
    simp only [mem_ofPred_eq]
    rcases whole x with hx|⟨k,hx⟩
    · simp [hx]
    rw [hx]
    exact ⟨fun h => by exact_mod_cast (show n < k by exact_mod_cast low.trans_lt h),
      fun h => high.trans_le h⟩
  rw [setLIntegral_congr_fun measurableSet_Ico eq, setLIntegral_const, Real.volume_Ico]
  simp

end Arche.Lessons.Astra.AnaIntegrateAnalysis1.Layers

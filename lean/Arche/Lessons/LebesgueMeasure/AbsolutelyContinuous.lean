import Mathlib

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.AbsolutelyContinuous

private lemma small {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Integrable g μ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set ℝ, μ S ≤ ENNReal.ofReal δ →
      (∫ x in S, ‖g x‖ ∂μ) ≤ ε := by
  have t := hg.norm.tendsto_setIntegral_nhds_zero (s := id)
    (l := comap (fun s : Set ℝ => μ s) (𝓝 0)) tendsto_comap
  obtain ⟨r,hr,h⟩ := (ENNReal.nhds_zero_basis.comap (fun s : Set ℝ => μ s)).mem_iff.mp
    (t (gt_mem_nhds he))
  obtain ⟨δ,_,hd,hd'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
  exact ⟨δ,ENNReal.ofReal_pos.mp hd,fun S hS =>
    le_of_lt (show (∫ x in S, ‖g x‖ ∂μ) < ε from h (show μ S < r from hS.trans_lt hd'))⟩

/-- ana.lebesgue.absolutely-continuous.proof, step 1. Bound the total growth by
the integral of the norm over the union of the disjoint open intervals. -/
theorem integralToAC {a b : ℝ} {f g : ℝ → ℝ} (hg : IntegrableOn g (Icc a b))
    (hf : ∀ x ∈ Icc a b, f x = f a + ∫ t in a..x, g t) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (s : Finset ℕ) (x y : ℕ → ℝ),
      (∀ i ∈ s, a ≤ x i ∧ x i < y i ∧ y i ≤ b) →
      (s : Set ℕ).PairwiseDisjoint (fun i => Ioo (x i) (y i)) →
      (∑ i ∈ s, (y i - x i)) ≤ δ → (∑ i ∈ s, |f (y i) - f (x i)|) ≤ ε := by
  intro ε he
  obtain ⟨δ,hd,hs⟩ := small hg he
  refine ⟨δ,hd,?_⟩
  intro s x y h dis len
  let J := fun i => Ioo (x i) (y i)
  let B := ⋃ i ∈ s, J i
  have sub (i) (hi : i ∈ s) : J i ⊆ Icc a b :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (h i hi).1 (h i hi).2.2)
  have sb : B ⊆ Icc a b := iUnion₂_subset sub
  have inte (z : ℝ) (hz : z ∈ Icc a b) : IntervalIntegrable g volume a z :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
      (hg.mono_set (Icc_subset_Icc le_rfl hz.2))
  have growth : (∑ i ∈ s, |f (y i) - f (x i)|) ≤ ∫ t in B, ‖g t‖ := by
    unfold B
    rw [integral_biUnion_finset s (fun _ _ => measurableSet_Ioo) dis
      (fun i hi => (hg.mono_set (sub i hi)).norm)]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨ha,hxy,hb⟩ := h i hi
    have hx : x i ∈ Icc a b := ⟨ha,hxy.le.trans hb⟩
    have hy : y i ∈ Icc a b := ⟨ha.trans hxy.le,hb⟩
    rw [hf _ hy,hf _ hx,add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (inte _ hy) (inte _ hx),
      intervalIntegral.integral_of_le hxy.le, ← Real.norm_eq_abs]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact norm_integral_le_integral_norm _
  have bound : volume.real B ≤ δ := by
    refine (measureReal_biUnion_finset_le s J).trans (le_trans ?_ len)
    apply Finset.sum_le_sum
    intro i hi
    rw [show J i = Ioo _ _ from rfl,Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr (h i hi).2.1.le)]
  have fin : volume B ≠ ⊤ := ne_of_lt ((measure_mono sb).trans_lt isCompact_Icc.measure_lt_top)
  have low : volume B ≤ ENNReal.ofReal δ := by
    simpa [measureReal_def,ENNReal.ofReal_toReal fin] using ENNReal.ofReal_le_ofReal bound
  have smallB := hs B ((Measure.restrict_le_self B).trans low)
  rw [Measure.restrict_restrict_of_subset sb] at smallB
  exact growth.trans smallB

/-- ana.lebesgue.absolutely-continuous.proof, step 2 up to the distribution
identity. The least point attaining a level is extended constantly above f b. -/
theorem growthMeasure {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hm : MonotoneOn f (Icc a b))
    (ac : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (s : Finset ℕ) (x y : ℕ → ℝ),
      (∀ i ∈ s, a ≤ x i ∧ x i < y i ∧ y i ≤ b) →
      (s : Set ℕ).PairwiseDisjoint (fun i => Ioo (x i) (y i)) →
      (∑ i ∈ s, (y i - x i)) ≤ δ → (∑ i ∈ s, |f (y i) - f (x i)|) ≤ ε) :
    ∃ s : ℝ → ℝ, Measurable s ∧
      (∀ t ∈ Ioc (f a) (f b), IsLeast {x ∈ Icc a b | t ≤ f x} (s t)) ∧
      let ν := (volume.restrict (Ioc (f a) (f b))).map s
      IsFiniteMeasure ν ∧ ∀ x ∈ Icc a b, ν (Icc a x) = ENNReal.ofReal (f x - f a) := by
  have hc : ContinuousOn f (Icc a b) := by
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨δ,hd,h⟩ := ac (ε/2) (half_pos he)
    have small (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : u < v) (d : v-u ≤ δ) :
        |f v - f u| ≤ ε/2 := by
      simpa using h {0} (fun _ => u) (fun _ => v) (fun _ _ => ⟨hu,huv,hv⟩)
        (by simp) (by simpa using d)
    refine ⟨δ,hd,?_⟩
    intro y hy dy
    rw [Real.dist_eq,abs_lt] at dy
    rw [Real.dist_eq]
    rcases lt_trichotomy x y with hxy|rfl|hyx
    · exact (small x y hx.1 hy.2 hxy dy.2.le).trans_lt (half_lt_self he)
    · simpa using he
    · rw [abs_sub_comm]
      exact (small y x hy.1 hx.2 hyx (by linarith)).trans_lt (half_lt_self he)
  have pick (t : ℝ) : ∃ z, IsLeast {x ∈ Icc a b | min t (f b) ≤ f x} z := by
    have cl := hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Ici (a := min t (f b)))
    exact (isCompact_Icc.of_isClosed_subset cl inter_subset_left).exists_isLeast
      ⟨b,right_mem_Icc.mpr hab,min_le_right t (f b)⟩
  choose s hs using pick
  have ms : Monotone s := by
    intro t u h
    exact (hs t).2 ⟨(hs u).1.1,(min_le_min_right _ h).trans (hs u).1.2⟩
  have spec (t) (ht : t ∈ Ioc (f a) (f b)) :
      IsLeast {x ∈ Icc a b | t ≤ f x} (s t) := by
    simpa only [min_eq_left ht.2] using hs t
  refine ⟨s,ms.measurable,spec,?_,?_⟩
  · have : IsFiniteMeasure (volume.restrict (Ioc (f a) (f b))) :=
      ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    infer_instance
  · intro x hx
    rw [Measure.map_apply ms.measurable measurableSet_Icc,
      Measure.restrict_apply (ms.measurable measurableSet_Icc)]
    have eq : s ⁻¹' Icc a x ∩ Ioc (f a) (f b) = Ioc (f a) (f x) := by
      ext t
      constructor
      · rintro ⟨h,ht⟩
        exact ⟨ht.1,(spec t ht).1.2.trans (hm (spec t ht).1.1 hx h.2)⟩
      · intro h
        have ht : t ∈ Ioc (f a) (f b) :=
          ⟨h.1,h.2.trans (hm hx (right_mem_Icc.mpr hab) hx.2)⟩
        exact ⟨⟨(spec t ht).1.1.1,(spec t ht).2 ⟨hx,h.2⟩⟩,ht⟩
    rw [eq,Real.volume_Ioc]

end Arche.Lessons.LebesgueMeasure.AbsolutelyContinuous

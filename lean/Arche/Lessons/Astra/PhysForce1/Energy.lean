import Mathlib

open Set Filter MeasureTheory Topology
noncomputable section
namespace Arche.Lessons.Astra.PhysForce1.Energy

theorem constant {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I)
    (hd : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f s = f t := by
  apply hI.is_const_of_fderivWithin_eq_zero
    (fun z hz => (hd z hz).differentiableWithinAt) _ hs ht
  intro z hz
  by_cases hu : UniqueDiffWithinAt ℝ I z
  · rw [(hd z hz).hasFDerivWithinAt.fderivWithin hu]
    simp
  exact fderivWithin_zero_of_not_uniqueDiffWithinAt hu

variable {I J : Set ℝ} {m : ℝ} {x v V D : ℝ → ℝ}

/-- Step 1, using the product and chain rules with derivatives relative to the intervals. -/
theorem derivative (hm : 0 < m) (hx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (hv : ∀ t ∈ I, HasDerivWithinAt v (-D (x t) / m) I t)
    (maps : MapsTo x I J) (hV : ∀ z ∈ J, HasDerivWithinAt V (D z) J z)
    (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => m / 2 * v s ^ 2 + V (x s)) 0 I t := by
  have kin := ((hv t ht).pow 2).const_mul (m/2)
  have pot := (hV _ (maps ht)).comp t (hx t ht) maps
  convert! kin.add pot using 1
  field_simp
  ring

theorem conserved (hI : Convex ℝ I) (hm : 0 < m)
    (hx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (hv : ∀ t ∈ I, HasDerivWithinAt v (-D (x t) / m) I t)
    (maps : MapsTo x I J) (hV : ∀ z ∈ J, HasDerivWithinAt V (D z) J z)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    m / 2 * v s ^ 2 + V (x s) = m / 2 * v t ^ 2 + V (x t) :=
  constant hI (derivative hm hx hv maps hV) hs ht

/-- Step 3, including the endpoints of arbitrary intervals. The FTC filter
construction follows Arche.Lessons.LinearOde.Variation.primitive. -/
theorem potential (hJ : Convex ℝ J) {F : ℝ → ℝ} (hc : ContinuousOn F J)
    {a : ℝ} (ha : a ∈ J) (z : ℝ) (hz : z ∈ J) :
    HasDerivWithinAt (fun u => -(∫ r in a..u, F r)) (-F z) J z := by
  have hm := hJ.ordConnected.measurableSet
  have : TendstoIxxClass Ioc (𝓟 J) (𝓟 J) :=
    tendstoIxxClass_principal.mpr fun _ hx _ hy =>
      Ioc_subset_Icc_self.trans (hJ.ordConnected.out hx hy)
  have : intervalIntegral.FTCFilter z (𝓝[J] z) (𝓝[J] z) :=
    { toTendstoIxxClass := tendstoIxxClass_inf
      pure_le := pure_le_nhdsWithin hz
      le_nhds := inf_le_left
      meas_gen := hm.nhdsWithin_isMeasurablyGenerated _ }
  have hi : IntervalIntegrable F volume a z :=
    (hc.mono (hJ.ordConnected.uIcc_subset ha hz)).intervalIntegrable
  exact (intervalIntegral.integral_hasDerivWithinAt_right hi
    (hc.stronglyMeasurableAtFilter_nhdsWithin hm z) (hc z hz)).neg

theorem energy :
    (∀ (I J : Set ℝ) (m : ℝ) (x v V D : ℝ → ℝ), Convex ℝ I → 0 < m →
      (∀ t ∈ I, HasDerivWithinAt x (v t) I t) →
      (∀ t ∈ I, HasDerivWithinAt v (-D (x t) / m) I t) →
      MapsTo x I J → (∀ z ∈ J, HasDerivWithinAt V (D z) J z) →
      ∃ E : ℝ, ∀ t ∈ I,
        HasDerivWithinAt (fun s => m / 2 * v s ^ 2 + V (x s)) 0 I t ∧
        m / 2 * v t ^ 2 + V (x t) = E ∧ V (x t) ≤ E ∧ (V (x t) = E ↔ v t = 0) ∧
        |v t| = Real.sqrt (2 / m * (E - V (x t)))) ∧
    (∀ (J : Set ℝ) (F : ℝ → ℝ), Convex ℝ J → ContinuousOn F J →
      (∃ V : ℝ → ℝ, ∀ z ∈ J, HasDerivWithinAt V (-F z) J z) ∧
      ∀ a ∈ J, ∀ z ∈ J, HasDerivWithinAt (fun u => -(∫ r in a..u, F r)) (-F z) J z) := by
  constructor
  · intro I J m x v V D hI hm hx hv maps hV
    rcases I.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact ⟨0, by simp⟩
    refine ⟨m/2 * v s ^ 2 + V (x s), fun t ht => ⟨derivative hm hx hv maps hV t ht, ?_⟩⟩
    rw [conserved hI hm hx hv maps hV hs ht]
    have h : 0 < m / 2 := by positivity
    refine ⟨rfl, le_add_of_nonneg_left (by positivity), ?_, ?_⟩
    · simp [h.ne', eq_comm]
    · rw [add_sub_cancel_right, ← mul_assoc, show (2:ℝ)/m * (m/2) = 1 by field_simp,
        one_mul, Real.sqrt_sq_eq_abs]
  · intro J F hJ hc
    refine ⟨?_, fun _ ha => potential hJ hc ha⟩
    rcases J.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, by simp⟩
    exact ⟨_, potential hJ hc ha⟩

end Arche.Lessons.Astra.PhysForce1.Energy

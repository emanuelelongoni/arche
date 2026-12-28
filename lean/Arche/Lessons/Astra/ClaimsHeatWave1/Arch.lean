import Mathlib
namespace Arche.Lessons.Astra.ClaimsHeatWave1.Arch
open MeasureTheory Set Real Filter Topology
noncomputable section

open scoped RealInnerProductSpace

/-- With the polar axis pointing from the listener to the origin,
the axial coordinate q runs from -t to t. The given cap area formula
2πt times height gives area density 2πt dq. -/
def areaFraction (d t : ℝ) :=
  (∫ q in -t..t, if t^2+d^2-2*d*q ≤ 1 then 2*π*t else 0) / (4*π*t^2)

theorem certificate (d t : ℝ) (hd : 1 < d) (ht : 0 < t) :
    (∀ c v : EuclideanSpace ℝ (Fin 3), ‖c‖ = d → ‖v‖ = t →
      (‖c+v‖ ≤ 1 ↔ t^2+d^2-2*d*(⟪-c,v⟫/d) ≤ 1)) ∧
    (|t-d| ≤ 1 → t*areaFraction d t = (1-(t-d)^2)/(4*d)) ∧
    (1 < |t-d| → areaFraction d t = 0) := by
  have dp : 0 < d := by linarith
  constructor
  · intro c v hc hv
    rw [inner_neg_left, show t^2+d^2-2*d*(-⟪c,v⟫/d) = ‖c+v‖^2 by
      rw [norm_add_sq_real, hc, hv]; field_simp; ring]
    constructor <;> intro h <;> nlinarith [norm_nonneg (c+v)]
  let a := (t^2+d^2-1)/(2*d)
  have ap : 0 < a := by unfold a; apply div_pos _ (by positivity); nlinarith
  have eq (q : ℝ) : t^2+d^2-2*d*q ≤ 1 ↔ a ≤ q := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    constructor <;> intro <;> linarith
  have inside : |t-d| ≤ 1 ↔ a ≤ t := by
    rw [← eq]
    constructor
    · intro h
      nlinarith [sq_abs (t-d), abs_nonneg (t-d)]
    · intro h
      apply abs_le.mpr
      constructor <;> nlinarith
  unfold areaFraction
  simp_rw [eq]
  have ind : (fun q : ℝ => if a ≤ q then 2*π*t else 0) =
      (Ici a).indicator (fun _ => 2*π*t) := by ext; simp [Set.indicator]
  have inter : Ioc (-t) t ∩ Ici a = Icc a t := by
    ext q
    simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨by linarith [h.1], h.2⟩,h.1⟩
  rw [ind, intervalIntegral.integral_of_le (by linarith : -t ≤ t),
    setIntegral_indicator measurableSet_Ici, inter]
  constructor
  · intro h
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (inside.mp h),
      intervalIntegral.integral_const, smul_eq_mul]
    unfold a
    field_simp
    ring
  · intro h
    rw [Icc_eq_empty_of_lt (lt_of_not_ge (mt inside.mpr h.not_ge)), setIntegral_empty, zero_div]

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Arch

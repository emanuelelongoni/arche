import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Circles

open Set Metric

def Curve (s : Set ℂ) := IsCompact s ∧ Nonempty (ChartedSpace ℝ s)

theorem circle (c : ℂ) (r : ℝ) (hr : 0 < r) : Curve (sphere c r) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let line : ℝ ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq ℝ E (by
    rw [Module.finrank_self,finrank_euclideanSpace_fin])
  let : ChartedSpace ℝ E := line.toContinuousLinearEquiv.toHomeomorph.chartedSpace
  let : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩
  let : ChartedSpace ℝ (sphere (0 : ℂ) 1) := ChartedSpace.comp ℝ E _
  let sim : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight c)
  have eq (z : ℂ) : z ∈ sphere (0:ℂ) 1 ↔ sim z ∈ sphere c r := by
    change z ∈ sphere (0:ℂ) 1 ↔ r • z + c ∈ sphere c r
    rw [mem_sphere,dist_zero_right,mem_sphere,dist_eq_norm,add_sub_cancel_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact ⟨fun h => by rw [h,mul_one],fun h => mul_left_cancel₀ hr.ne' (h.trans (mul_one r).symm)⟩
  let e : sphere (0:ℂ) 1 ≃ₜ sphere c r := sim.subtype eq
  exact ⟨isCompact_sphere _ _,⟨e.chartedSpace⟩⟩

theorem Curve.union {A B : Set ℂ} (ha : Curve A) (hb : Curve B)
    (d : Disjoint A B) : Curve (A ∪ B) := by
  classical
  let := isCompact_iff_compactSpace.mp ha.1
  let := isCompact_iff_compactSpace.mp hb.1
  let := ha.2.some
  let := hb.2.some
  let : ChartedSpace ℝ (A ⊕ B) := ChartedSpace.sumOfNonempty
  have cont : Continuous (Equiv.Set.union d).symm := by
    rw [continuous_sum_dom]
    exact ⟨continuous_subtypeVal.subtype_mk _,continuous_subtypeVal.subtype_mk _⟩
  exact ⟨ha.1.union hb.1,⟨cont.homeoOfEquivCompactToT2.chartedSpace⟩⟩

theorem three (a b c : ℂ) (r s t : ℝ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (ab : Disjoint (sphere a r) (sphere b s))
    (ac : Disjoint (sphere a r) (sphere c t))
    (bc : Disjoint (sphere b s) (sphere c t)) :
    Curve (sphere a r ∪ sphere b s ∪ sphere c t) :=
  ((circle a r hr).union (circle b s hs) ab).union (circle c t ht)
    (Set.disjoint_union_left.mpr ⟨ac,bc⟩)

end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars2.Circles

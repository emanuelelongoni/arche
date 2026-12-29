import Mathlib

/-! Regular heights and the one-dimensional instance of Sard's theorem.
The pointwise derivative within the interval suffices, even without
continuity of the derivative. -/

namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Regular

open MeasureTheory Set Filter Topology

theorem certificate (a b : ℝ) (f d : ℝ → ℝ)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (d x) (Icc a b) x) :
    (∀ c : ℝ, (∀ x ∈ Icc a b, f x = c → d x ≠ 0) →
      {x ∈ Icc a b | f x = c}.Finite) ∧
    volume (f '' {x ∈ Icc a b | d x = 0}) = 0 := by
  constructor
  · intro c reg
    let S := {x ∈ Icc a b | f x = c}
    have sub : S ⊆ Icc a b := fun _ h => h.1
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact (show S.Infinite from hinf) isCompact_Icc sub
    -- Approach the accumulation point along the other points of this level.
    have : (𝓝[S \ {x}] x).NeBot := accPt_principal_iff_nhdsWithin.mp hacc
    have same : ∀ᶠ y in 𝓝[S \ {x}] x, f y = c :=
      eventually_mem_nhdsWithin.mono fun _ hy => hy.1.2
    have level : f x = c := by
      have lim := ((hd x hx).mono (show S \ {x} ⊆ Icc a b from
        sdiff_subset.trans sub)).continuousWithinAt
      exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' (same.mono fun _ hy => hy.symm))
    -- The difference quotients are zero throughout this punctured level.
    apply reg x hx level
    have slopes := hasDerivWithinAt_iff_tendsto_slope.mp ((hd x hx).mono sub)
    apply tendsto_nhds_unique slopes
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [same] with y hy
    simp [slope_def_field, hy, level]
  · -- Apply the equal-dimensional critical image theorem with the
    -- derivative restricted to the critical set, including the endpoints.
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => ContinuousLinearMap.toSpanSingleton ℝ (d x))
    · exact fun x hx => (hd x hx.1).hasFDerivWithinAt.mono fun _ hy => hy.1
    · exact fun x hx => (ContinuousLinearMap.det_toSpanSingleton (d x)).trans hx.2

end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers1.Regular

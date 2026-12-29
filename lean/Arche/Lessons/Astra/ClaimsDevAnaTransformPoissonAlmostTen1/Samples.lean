import Arche.Lessons.Transform.Sampling


namespace Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Samples

open Filter Real Set MeasureTheory

theorem certificate (g : ℝ → ℂ) (hg : Continuous g)
    (hs : ∀ y, y ∉ Icc (-1/2 : ℝ) (1/2) → g y = 0) :
    let f := fun x : ℝ => ∫ y in (-1/2 : ℝ)..1/2,
      Complex.exp (↑(2 * π * y * x) * Complex.I) * g y
    TendstoUniformly (fun (N : ℕ) (x : ℝ) =>
      ∑ n ∈ Finset.Icc (-(N:ℤ)) N, f n * sinc (π*(x-n))) f atTop := by
  intro f
  have hc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1/2:ℝ)) (b := 1/2)) fun y hy => by
      by_contra hn
      exact hy (hs y hn)
  have h := (Arche.Lessons.Transform.Sampling.sampling
    (hg.memLp_of_hasCompactSupport hc) (Eventually.of_forall hs)).2
  rw [hasSumUniformly_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at h
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  exact (Finset.tendsto_Icc_neg (R := ℤ)).eventually (h ε he)

end Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Samples

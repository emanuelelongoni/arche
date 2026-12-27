import Arche.Lessons.RiemannIntegral.Moments

open Set
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Moments

theorem certificate {G : ℝ → ℝ} (hc : ContinuousOn G (Icc 0 1))
    (moments : ∀ n : ℕ, (∫ x in (0:ℝ)..1, x^n * G x) = 0) :
    ∀ x ∈ Icc (0:ℝ) 1, G x = 0 :=
  Arche.Lessons.RiemannIntegral.Moments.vanishes hc moments

end Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises1.Moments

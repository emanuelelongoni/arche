import Mathlib

namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Sum

open AddCircle

theorem certificate (f : C(AddCircle 1, ℂ)) (h : Summable fun n => ‖fourierCoeff f n‖)
    (x : AddCircle 1) : f x = ∑' n : ℤ, fourierCoeff f n * fourier n x := by
  exact (hasSum_fourier_series_apply_of_summable (f := f) h.of_norm x).tsum_eq.symm

end Arche.Lessons.Astra.ClaimsFourierSeries1.Sum

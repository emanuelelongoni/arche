import Mathlib

namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Sum


theorem certificate (f : C(AddCircle 1, ℂ)) (h : Summable fun n => ‖AddCircle.fourierCoeff f n‖)
    (x : AddCircle 1) : f x = ∑' n : ℤ, AddCircle.fourierCoeff f n * AddCircle.fourier n x := by
  exact (AddCircle.hasSum_fourier_series_apply_of_summable (f := f) h.of_norm x).tsum_eq.symm

end Arche.Lessons.Astra.ClaimsFourierSeries1.Sum

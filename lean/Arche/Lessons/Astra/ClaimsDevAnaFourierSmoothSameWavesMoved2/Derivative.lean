import Arche.Lessons.Next.CxWaves.SmoothConverse
open Arche.Lessons.Next.CxWaves.Localisation
open Arche.Lessons.Next.CxWaves.SmoothConverse
open Arche.Lessons.FourierSeries.Smooth (F repeated w)
open scoped ContDiff Real
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Derivative

theorem shares_of_derivatives {f : ℝ → ℂ} (hp : Function.Periodic f 1)
    (h : ContDiff ℝ ∞ f) (h0 : coeff f 0 = 5) (h1 : coeff f 1 = 2) :
    coeff (deriv f) 0 = 0 ∧ coeff (iteratedDeriv 2 f) 1 = -8 * (π:ℂ)^2 ∧
    coeff (iteratedDeriv 4 f) 1 = 32 * (π:ℂ)^4 := by
  have hc (j : ℕ) : Continuous (iteratedDeriv j f) :=
    h.continuous_iteratedDeriv j (by exact_mod_cast le_top)
  let g (j : ℕ) : F := circle (iteratedDeriv j f) (hc j) (iteratedDeriv_periodic hp j)
  have he (k : ℕ) (n : ℤ) : coeff (iteratedDeriv k f) n = (w * n)^k * coeff f n := by
    have d (j : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
      rw [iteratedDeriv_succ]
      exact ((h.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)) x).hasDerivAt
    simpa only [g,a_circle,iteratedDeriv_zero] using (repeated g k fun j _ x => d j x).1 n
  have sq : w^2 = -4 * (π:ℂ)^2 := by
    rw [w, mul_pow, Complex.I_sq]
    ring
  rw [← iteratedDeriv_one, he, he, he, h0, h1, Int.cast_zero, Int.cast_one, mul_zero,
      mul_one, sq, show w^4 = (w^2)^2 by ring, sq]
  norm_num
  constructor <;> ring

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Derivative

import Arche.Lessons.Approximation.Legendre
import Arche.Lessons.Packing.Slices

set_option autoImplicit false
namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Shared
noncomputable section

open Arche.Lessons.Approximation.Legendre
open Polynomial

lemma step (n : ℕ) (hn : 0 < n) (t : ℝ) :
    (n+1 : ℝ) * (P (n+1)).eval t =
    (2*n+1 : ℝ) * t * (P n).eval t - n * (P (n-1)).eval t := by
  simpa only [eval_mul, eval_C, eval_X, eval_sub] using
    congrArg (eval t) (recurrence n hn)

lemma p0 (t : ℝ) : (P 0).eval t = 1 := by simp [P]

lemma p1 (t : ℝ) : (P 1).eval t = t := by
  norm_num [P, base, derivative_pow]
  ring

open Arche.Lessons.Packing.Slices

lemma isP (k : ℕ) : IsP 3 k (P k) := by
  refine ⟨?_, endpoint k, ?_⟩
  · have ne : P k ≠ 0 := fun h => by simpa [h] using endpoint k
    rw [degree_eq_natDegree ne, (leading k).1]
  · intro p hp
    simpa [mul_comm] using lower k p hp

end
end Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Shared

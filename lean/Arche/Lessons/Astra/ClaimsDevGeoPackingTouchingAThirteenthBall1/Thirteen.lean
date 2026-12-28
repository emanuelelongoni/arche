import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Shared
open MeasureTheory Metric Set Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)
open Arche.Lessons.Packing.Slices
open Arche.Lessons.Packing
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Thirteen
noncomputable section

open Shared
def f : ℝ[X] := (2*X-1)*(3*X+1)^2*(9*X+8)^2

theorem certificate :
    (∀ k ≤ 5, IsP 3 k (P k)) ∧
    f = 348 * P 0 + C (6866/7) * P 1 + 1310 * P 2 + 1152 * P 3 +
      648 * P 4 + C (1296/7) * P 5 ∧ f.eval 1 = 4624 := by
  refine ⟨isP_P, ?_, by norm_num [f]⟩
  apply Polynomial.funext
  intro t
  norm_num [f,P]
  ring


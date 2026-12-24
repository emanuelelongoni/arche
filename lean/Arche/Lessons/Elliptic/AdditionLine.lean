import Mathlib

open PeriodPair Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Elliptic.AdditionLine

variable (L : PeriodPair)

def line (A B z : ℂ) := ℘'[L] z - A * ℘[L] z - B

/-- ana.elliptic.addition.proof-by-a-line, the two prescribed zeros. -/
theorem through (u v : ℂ) (h : ℘[L] u ≠ ℘[L] v) :
    let A := (℘'[L] u - ℘'[L] v) / (℘[L] u - ℘[L] v)
    let B := ℘'[L] u - A * ℘[L] u
    line L A B u = 0 ∧ line L A B v = 0 := by
  dsimp [line]
  constructor
  · ring
  · have hn := sub_ne_zero.mpr h
    field_simp
    ring

/-- ana.elliptic.addition.proof-by-a-line, the triple pole's leading coefficient. -/
theorem leading (A B : ℂ) :
    Tendsto (fun z => z^3 * line L A B z) (𝓝[≠] 0) (𝓝 (-2)) := by
  let g := fun z : ℂ => z^3 * (℘'[L - (0 : ℂ)] z - A * ℘[L - (0 : ℂ)] z - B) - 2 - A*z
  have hp := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hd := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 (-2)) := by
    simpa [g] using hg.continuousWithinAt (s := ({0} : Set ℂ)ᶜ) |>.tendsto
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 0 at hz
  unfold g line
  rw [← L.weierstrassPExcept_add 0, ← L.derivWeierstrassPExcept_sub 0]
  simp only [Submodule.coe_zero, sub_zero]
  field_simp
  ring

lemma divided (A B x y : ℂ) (h : x ≠ y)
    (hx : (A*x+B)^2 = 4*x^3-L.g₂*x-L.g₃)
    (hy : (A*y+B)^2 = 4*y^3-L.g₂*y-L.g₃) :
    4*(x^2+x*y+y^2)-L.g₂-A^2*(x+y)-2*A*B = 0 := by
  apply (mul_eq_zero.mp (show (x-y)*(4*(x^2+x*y+y^2)-L.g₂-A^2*(x+y)-2*A*B) = 0 by
    linear_combination hy - hx)).resolve_left (sub_ne_zero.mpr h)

/-- ana.elliptic.addition.proof-by-a-line, Viète's calculation for any three
distinct abscissae of intersections with the cubic. -/
theorem sumRoots (A B x y z : ℂ) (h : x ≠ y) (i : x ≠ z) (j : y ≠ z)
    (hx : (A*x+B)^2 = 4*x^3-L.g₂*x-L.g₃)
    (hy : (A*y+B)^2 = 4*y^3-L.g₂*y-L.g₃)
    (hz : (A*z+B)^2 = 4*z^3-L.g₂*z-L.g₃) :
    z = 1/4*A^2-x-y := by
  have p := divided L A B x y h hx hy
  have q := divided L A B x z i hx hz
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (y-z)*(z-(1/4*A^2-x-y)) = 0 by
    linear_combination p/4 - q/4)).resolve_left (sub_ne_zero.mpr j)

end Arche.Lessons.Elliptic.AdditionLine

import Arche.Lessons.Derivatives.Rules

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.TwoCameras.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.deriv.mean-value.two-cameras`, stated in
the section "Calculating with errors" (the slope of the root).
-/

/-- The claim `m5`. As in the text, it comes from the slope `2x` of the square and the slope of the
inverse (`ana.deriv.inverse`), here on the interval from 0 to `x + 1`. -/
theorem certificate (x : ℝ) (hx : 0 < x) :
    -- the root leads from `x²` back to `x`; the square has the slope `2x`, which is not 0
    √(x ^ 2) = x ∧ HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x ∧ 2 * x ≠ 0 ∧
    -- the slope of the root at `x²`
    HasDerivAt Real.sqrt (1 / (2 * x)) (x ^ 2) := by
  have sq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have inj : InjOn (fun t : ℝ => t ^ 2) (Icc 0 (x + 1)) := fun u hu v hv e =>
    (sq_eq_sq₀ hu.1 hv.1).1 e
  have back := Arche.Lessons.Derivatives.Rules.inverse (f := fun t : ℝ => t ^ 2)
    (show x ∈ Ioo 0 (x + 1) from ⟨hx, by linarith⟩) (by fun_prop) inj sq (by positivity)
  refine ⟨Real.sqrt_sq hx.le, sq, by positivity, back.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds (show 0 < x ^ 2 by positivity)
    (show x ^ 2 < (x + 1) ^ 2 by nlinarith)] with y hy
  have mem : √y ∈ Icc 0 (x + 1) :=
    ⟨Real.sqrt_nonneg y, Real.sqrt_le_iff.2 ⟨by linarith, hy.2.le⟩⟩
  have := inj.leftInvOn_invFunOn mem
  simpa only [Real.sq_sqrt hy.1.le] using this.symm

end Arche.Developments.TwoCameras.Claim5

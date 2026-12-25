import Mathlib.Analysis.Calculus.FDeriv.Partial

set_option autoImplicit false

/-!
Linear maps from the plane to the numbers, and the derivative of a function with continuous partial
derivatives, for the claims `m5` and `m6` of `dev.ana.linearise.symmetric.four-corners`.

The plane is `ℝ × ℝ`. Open sets, limits and derivatives there are the same as for the Euclidean
distance.
-/

namespace Arche.Developments.FourCorners.Basic

open Filter Topology

/-- The linear map that takes the step `(h, k)` to `p h + q k`. -/
noncomputable def form (p q : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem form_apply (p q : ℝ) (v : ℝ × ℝ) : form p q v = p * v.1 + q * v.2 := by simp [form]

/-- A function on an open set of the plane with continuous partial derivatives `px` and `py` has the
derivative `px h + py k`. -/
theorem hasFDerivAt_of_partials {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p px py : ℝ × ℝ → ℝ}
    (hx : ∀ z ∈ U, HasDerivAt (fun s => p (s, z.2)) (px z) z.1)
    (hy : ∀ z ∈ U, HasDerivAt (fun s => p (z.1, s)) (py z) z.2)
    (cx : ContinuousOn px U) (cy : ContinuousOn py U) {z : ℝ × ℝ} (hz : z ∈ U) :
    HasFDerivAt p (form (px z) (py z)) z := by
  have near := hU.mem_nhds hz
  have H := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := z) (f := fun x y => p (x, y))
    (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (px (x, y)))
    (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (py (x, y)))
    (by filter_upwards [near] with v hv using (hx v hv).hasFDerivAt)
    (by filter_upwards [near] with v hv using (hy v hv).hasFDerivAt)
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      (cx.continuousAt near))
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
      (cy.continuousAt near))
  refine H.hasFDerivAt.congr_fderiv ?_
  ext <;> simp [form, Function.HasUncurry.uncurry]

end Arche.Developments.FourCorners.Basic

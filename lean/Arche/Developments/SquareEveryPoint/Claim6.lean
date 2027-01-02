import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m6` of `dev.ana.complex.cauchy-riemann.square-every-point`, stated in the
problem "Water in a corner".

`dx u z` and `dy u z` are the partial derivatives of a real function `u` on the plane at `z`: the
derivatives at `0` of the functions `t ↦ u(z + t)` and `t ↦ u(z + it)` of one real variable. The
gradient is written as the complex number `∂ₓu + i·∂ᵧu`, so a quarter turn to the left is the
multiplication by `i`.
-/

namespace Arche.Developments.SquareEveryPoint.Claim6

open Complex

/-- The partial derivative in the direction of `x`. -/
noncomputable def dx (u : ℂ → ℝ) (z : ℂ) : ℝ := deriv (fun t : ℝ => u (z + t)) 0

/-- The partial derivative in the direction of `y`. -/
noncomputable def dy (u : ℂ → ℝ) (z : ℂ) : ℝ := deriv (fun t : ℝ => u (z + t * I)) 0

/-- The gradient, the arrow `(∂ₓu, ∂ᵧu)`. -/
noncomputable def grad (u : ℂ → ℝ) (z : ℂ) : ℂ := ⟨dx u z, dy u z⟩

theorem dx_eq {u : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ} {z : ℂ} (h : HasFDerivAt u L z) : dx u z = L 1 := by
  have e : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 :=
    (((hasDerivAt_id' (0 : ℂ)).const_add z).comp_ofReal)
  exact (h.comp_hasDerivAt_of_eq 0 e (by simp)).deriv

theorem dy_eq {u : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ} {z : ℂ} (h : HasFDerivAt u L z) : dy u z = L I := by
  have e : HasDerivAt (fun t : ℝ => z + (t : ℂ) * I) I 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const I).const_add z).comp_ofReal
  exact (h.comp_hasDerivAt_of_eq 0 e (by simp)).deriv

/-- The partial derivatives of the two parts, read off from the complex derivative. -/
theorem parts {f : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt f d z) :
    dx (fun w => (f w).re) z = d.re ∧ dy (fun w => (f w).re) z = -d.im ∧
      dx (fun w => (f w).im) z = d.im ∧ dy (fun w => (f w).im) z = d.re := by
  have hr := reCLM.hasFDerivAt.comp z h.complexToReal_fderiv
  have hi := imCLM.hasFDerivAt.comp z h.complexToReal_fderiv
  refine ⟨(dx_eq hr).trans ?_, (dy_eq hr).trans ?_, (dx_eq hi).trans ?_, (dy_eq hi).trans ?_⟩ <;>
    simp

/-- The first partial derivatives of a holomorphic function are again parts of such functions. -/
theorem second {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ}
    (hz : z ∈ U) (g : ℂ → ℝ) (hg : ∀ w ∈ U, g w = (deriv f w).re) (g' : ℂ → ℝ)
    (hg' : ∀ w ∈ U, g' w = (deriv f w).im) :
    dx g z = (deriv (deriv f) z).re ∧ dy g z = -(deriv (deriv f) z).im ∧
      dx g' z = (deriv (deriv f) z).im ∧ dy g' z = (deriv (deriv f) z).re := by
  have hd := ((hf.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  obtain ⟨a, b, c, d⟩ := parts hd
  have hr := reCLM.hasFDerivAt.comp z hd.complexToReal_fderiv
  have hi := imCLM.hasFDerivAt.comp z hd.complexToReal_fderiv
  have er : g =ᶠ[nhds z] fun w => (deriv f w).re := by
    filter_upwards [hU.mem_nhds hz] with w hw using hg w hw
  have ei : g' =ᶠ[nhds z] fun w => (deriv f w).im := by
    filter_upwards [hU.mem_nhds hz] with w hw using hg' w hw
  have hr' := hr.congr_of_eventuallyEq er
  have hi' := hi.congr_of_eventuallyEq ei
  exact ⟨((dx_eq hr').trans (dx_eq hr).symm).trans a, ((dy_eq hr').trans (dy_eq hr).symm).trans b,
    ((dx_eq hi').trans (dx_eq hi).symm).trans c, ((dy_eq hi').trans (dy_eq hi).symm).trans d⟩

/-- The claim `m6`. -/
theorem certificate :
    (∀ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ f U →
      let u : ℂ → ℝ := fun z => (f z).re
      let v : ℂ → ℝ := fun z => (f z).im
      -- `u` and `v` are differentiable in the plane, so the partial derivatives exist
      (DifferentiableOn ℝ u U ∧ DifferentiableOn ℝ v U) ∧
      -- the gradient of `v` is that of `u` after a quarter turn to the left
      (∀ z ∈ U, (dx v z = -dy u z ∧ dy v z = dx u z) ∧ grad v z = I * grad u z ∧
        √(dx u z ^ 2 + dy u z ^ 2) = ‖deriv f z‖ ∧ √(dx v z ^ 2 + dy v z ^ 2) = ‖deriv f z‖) ∧
      -- the page's argument: if the mixed second derivatives of `v` agree at `z`, the sum is 0
      (∀ z ∈ U, dx (dy v) z = dy (dx v) z → dx (dx u) z + dy (dy u) z = 0) ∧
      -- `u` and `v` always have continuous second derivatives and the sum is always 0
      (ContDiffOn ℝ 2 u U ∧ ContDiffOn ℝ 2 v U) ∧
      ∀ z ∈ U, dx (dy v) z = dy (dx v) z ∧ dx (dx u) z + dy (dy u) z = 0) ∧
    -- the example `f(z) = z²`, with `u = x² - y²` and `v = 2xy`
    (let u : ℂ → ℝ := fun z => z.re ^ 2 - z.im ^ 2
      let v : ℂ → ℝ := fun z => 2 * z.re * z.im
      (∀ z : ℂ, z ^ 2 = u z + v z * I) ∧
      (∀ x y : ℝ, dx u (x + y * I) = 2 * x ∧ dy u (x + y * I) = -2 * y) ∧
      -- a path on a time interval `J` with the velocity `(2x, -2y)`: `v` is constant along it
      (∀ (J : Set ℝ) (x y : ℝ → ℝ), J.OrdConnected →
        (∀ t ∈ J, HasDerivWithinAt x (2 * x t) J t) →
        (∀ t ∈ J, HasDerivWithinAt y (-2 * y t) J t) →
        ∀ s ∈ J, ∀ t ∈ J, v (x s + y s * I) = v (x t + y t * I)) ∧
      -- the velocity on the two axes
      ∀ x y : ℝ, grad u (y * I) = ⟨0, -2 * y⟩ ∧ grad u x = ⟨2 * x, 0⟩) := by
  constructor
  · intro f U hU hf u v
    have hd : ∀ z ∈ U, HasDerivAt f (deriv f z) z := fun z hz =>
      (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hC : ContDiffOn ℝ 2 f U := (hf.contDiffOn hU).restrict_scalars ℝ
    have cr : ∀ z ∈ U, dx v z = -dy u z ∧ dy v z = dx u z := by
      intro z hz
      obtain ⟨a, b, c, d⟩ := parts (hd z hz)
      exact ⟨by rw [b, neg_neg]; exact c, d.trans a.symm⟩
    have hs : ∀ z ∈ U, dx (dy v) z = dy (dx v) z ∧ dx (dx u) z + dy (dy u) z = 0 := by
      intro z hz
      have p := fun w (hw : w ∈ U) => parts (hd w hw)
      have a := second hU hf hz (dy v) (fun w hw => (p w hw).2.2.2) (dx v)
        (fun w hw => (p w hw).2.2.1)
      have b := second hU hf hz (dx u) (fun w hw => (p w hw).1) (fun w => -dy u w)
        (fun w hw => by rw [(p w hw).2.1, neg_neg])
      have c : dy (fun w => -dy u w) z = -dy (dy u) z := deriv.fun_neg
      refine ⟨by rw [a.1, a.2.2.2], ?_⟩
      rw [b.1, ← neg_neg (dy (dy u) z), ← c, b.2.2.2, add_neg_cancel]
    refine ⟨⟨?_, ?_⟩, fun z hz => ⟨cr z hz, ?_, ?_, ?_⟩, fun z hz h => ?_, ⟨?_, ?_⟩, hs⟩
    · exact reCLM.differentiable.comp_differentiableOn (hf.restrictScalars ℝ)
    · exact imCLM.differentiable.comp_differentiableOn (hf.restrictScalars ℝ)
    · apply Complex.ext <;> simp [grad, cr z hz]
    · obtain ⟨a, b, -, -⟩ := parts (hd z hz)
      rw [a, b, norm_eq_sqrt_sq_add_sq, neg_sq]
    · obtain ⟨-, -, c, d⟩ := parts (hd z hz)
      rw [c, d, norm_eq_sqrt_sq_add_sq, add_comm]
    · -- `u_xx = v_yx` and `u_yy = -v_xy`
      have near : ∀ᶠ w in nhds z, dx v w = -dy u w ∧ dy v w = dx u w :=
        Filter.eventually_of_mem (hU.mem_nhds hz) cr
      have c₁ : Filter.Tendsto (fun t : ℝ => z + (t : ℂ)) (nhds 0) (nhds z) := by
        have : Continuous fun t : ℝ => z + (t : ℂ) := by fun_prop
        simpa using this.tendsto 0
      have c₂ : Filter.Tendsto (fun t : ℝ => z + (t : ℂ) * I) (nhds 0) (nhds z) := by
        have : Continuous fun t : ℝ => z + (t : ℂ) * I := by fun_prop
        simpa using this.tendsto 0
      have e₁ : dx (dx u) z = dx (dy v) z :=
        Filter.EventuallyEq.deriv_eq ((c₁.eventually near).mono fun t h => h.2.symm)
      have e₂ : dy (dx v) z = -dy (dy u) z := by
        have : dy (dx v) z = dy (fun w => -dy u w) z :=
          Filter.EventuallyEq.deriv_eq ((c₂.eventually near).mono fun t h => h.1)
        exact this.trans deriv.fun_neg
      rw [e₁, h, e₂, neg_add_cancel]
    · exact reCLM.contDiff.comp_contDiffOn hC
    · exact imCLM.contDiff.comp_contDiffOn hC
  · intro u v
    have sq : ∀ z : ℂ, z ^ 2 = u z + v z * I := by
      intro z
      apply Complex.ext <;> simp [u, v, pow_two]
      ring
    have hu : u = fun z => (z ^ 2).re := by
      funext z
      simp [u, pow_two]
    have g : ∀ z : ℂ, dx u z = 2 * z.re ∧ dy u z = -2 * z.im := by
      intro z
      obtain ⟨a, b, -, -⟩ := parts (hasDerivAt_pow 2 z)
      rw [hu]
      refine ⟨a.trans (by simp), b.trans (by simp)⟩
    refine ⟨sq, fun x y => by simpa using g (x + y * I), ?_, fun x y => ⟨?_, ?_⟩⟩
    · intro J x y hJ hx hy s hs t ht
      have key : ∀ r ∈ J, HasDerivWithinAt (fun r => 2 * x r * y r) 0 J r := by
        intro r hr
        convert ((hx r hr).const_mul 2).fun_mul (hy r hr) using 1
        ring
      have := hJ.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) key
        (fun _ _ => by simp) hs ht
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
      simpa [v] using this.symm
    · apply Complex.ext <;> simp [grad, g]
    · apply Complex.ext <;> simp [grad, g]

end Arche.Developments.SquareEveryPoint.Claim6

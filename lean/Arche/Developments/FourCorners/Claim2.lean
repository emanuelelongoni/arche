import Arche.Lessons.First.W5Linearise.FalseMixed

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.ana.linearise.symmetric.four-corners`, stated in the section
"Four corners". The function and the calculations are those of `ana.linearise.false-mixed.witness`.
-/

namespace Arche.Developments.FourCorners.Claim2

open Filter Topology Arche.Lessons.First.W5Linearise.FalseMixed

/-- The statement of the block "The order never matters?": let `f` have the continuous partial
derivatives `fx` and `fy`, let `fxy` be the slope of `fy` along the first axis and `fyx` the slope of
`fx` along the second, at every point of the plane. Then these two are equal at every point. -/
def Block : Prop :=
  ∀ f fx fy fxy fyx : ℝ × ℝ → ℝ,
    (∀ x y, HasDerivAt (fun s => f (s, y)) (fx (x, y)) x) →
    (∀ x y, HasDerivAt (fun s => f (x, s)) (fy (x, y)) y) →
    Continuous fx → Continuous fy →
    (∀ x y, HasDerivAt (fun s => fy (s, y)) (fxy (x, y)) x) →
    (∀ x y, HasDerivAt (fun s => fx (x, s)) (fyx (x, y)) y) →
    ∀ z, fxy z = fyx z

/-- The claim `m2`. -/
theorem certificate :
    ∃ f fx fy fxy fyx : ℝ × ℝ → ℝ,
      -- the function
      (f (0, 0) = 0 ∧ ∀ x y, (x, y) ≠ (0, 0) →
        f (x, y) = x * y * ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2))) ∧
      -- its partial derivatives exist everywhere and are continuous
      (∀ x y, HasDerivAt (fun s => f (s, y)) (fx (x, y)) x) ∧
      (∀ x y, HasDerivAt (fun s => f (x, s)) (fy (x, y)) y) ∧
      Continuous fx ∧ Continuous fy ∧
      -- so `f` is continuously differentiable
      ContDiff ℝ 1 f ∧
      -- at the distance `r` from the origin they have at most the size `6 r`
      (∀ x y, |fx (x, y)| ≤ 6 * √(x ^ 2 + y ^ 2) ∧ |fy (x, y)| ≤ 6 * √(x ^ 2 + y ^ 2)) ∧
      -- the difference quotient of the text, and the values on the axes
      (∀ t y, t ≠ 0 → y ≠ 0 →
        (f (t, y) - f (0, y)) / t = y * ((t ^ 2 - y ^ 2) / (t ^ 2 + y ^ 2))) ∧
      (∀ y, fx (0, y) = -y) ∧ (∀ x, fy (x, 0) = x) ∧
      -- both mixed second partial derivatives exist everywhere
      (∀ x y, HasDerivAt (fun s => fy (s, y)) (fxy (x, y)) x) ∧
      (∀ x y, HasDerivAt (fun s => fx (x, s)) (fyx (x, y)) y) ∧
      -- at the origin they are different
      fyx (0, 0) = -1 ∧ fxy (0, 0) = 1 ∧
      -- so the statement of the block is false
      ¬ Block ∧
      -- three corners have the value 0; the quotient and its two limits
      (∀ h k, f (h, 0) = 0 ∧ f (0, k) = 0 ∧
        f (h, k) - f (h, 0) - f (0, k) + f (0, 0) = f (h, k)) ∧
      (∀ h k, h ≠ 0 → k ≠ 0 → f (h, k) / (h * k) = (h ^ 2 - k ^ 2) / (h ^ 2 + k ^ 2)) ∧
      (∀ k, k ≠ 0 → Tendsto (fun h => f (h, k) / (h * k)) (𝓝[≠] 0) (𝓝 (-1))) ∧
      (∀ h, h ≠ 0 → Tendsto (fun k => f (h, k) / (h * k)) (𝓝[≠] 0) (𝓝 1)) := by
  have hxy : ∀ x y, HasDerivAt (fun s => gy (s, y)) (dx gy (x, y)) x := fun x y =>
    (exists_xy (x, y)).hasDerivAt
  have hyx : ∀ x y, HasDerivAt (fun s => gx (x, s)) (dy gx (x, y)) y := fun x y =>
    (exists_yx (x, y)).hasDerivAt
  have vyx : dy gx (0, 0) = -1 := mixed_yx.deriv
  have vxy : dx gy (0, 0) = 1 := mixed_xy.deriv
  have f0 : f (0, 0) = 0 := (f_axes 0).1
  have q (h k : ℝ) : quotient h k = f (h, k) / (h * k) := by simp [quotient, f_axes]
  refine ⟨f, gx, gy, dx gy, dy gx, ⟨f0, fun x y _ => f_eq x y⟩, hasDerivAt_x, hasDerivAt_y,
    continuous_gx, continuous_gy, contDiff_f, bound, ?_, gx_axis, gy_axis, hxy, hyx, vyx, vxy, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro t y ht _
    rw [(f_axes y).2, f_eq, sub_zero, mul_assoc, mul_div_cancel_left₀ _ ht]
  · intro B
    have := B f gx gy _ _ hasDerivAt_x hasDerivAt_y continuous_gx continuous_gy hxy hyx (0, 0)
    rw [vxy, vyx] at this
    norm_num at this
  · intro h k
    simp [f_axes]
  · intro h k hh hk
    rw [← q, quotient_eq hh hk]
  · intro k hk
    simpa only [q] using first_h hk
  · intro h hh
    simpa only [q] using first_k hh

end Arche.Developments.FourCorners.Claim2

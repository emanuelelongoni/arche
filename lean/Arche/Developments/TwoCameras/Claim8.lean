import Arche.Lessons.Derivatives.MeanValue

set_option autoImplicit false

open Set Filter Topology

namespace Arche.Developments.TwoCameras.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.deriv.mean-value.two-cameras`, stated in
the exercise "A walk in the plane".
-/

/-- The claim `m8`. At the time `t` the walker is at the point `(g(t), f(t))`. -/
theorem certificate :
    (∀ (a b : ℝ), a < b → ∀ f f' g g' : ℝ → ℝ, ContinuousOn f (Icc a b) →
      ContinuousOn g (Icc a b) → (∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) →
      (∀ t ∈ Ioo a b, HasDerivAt g (g' t) t) →
      -- the function of the hint has the same value at both ends
      ((f b - f a) * g a - (g b - g a) * f a = f b * g a - g b * f a ∧
        (f b - f a) * g b - (g b - g a) * f b = f b * g a - g b * f a) ∧
      -- the moment, and there the velocity is a multiple of the way, if there is a way
      ∃ t ∈ Ioo a b, (f b - f a) * g' t = (g b - g a) * f' t ∧
        ((g a, f a) ≠ (g b, f b) →
          ∃ c : ℝ, (g' t, f' t) = c • (g b - g a, f b - f a))) ∧
    -- the walk round the circle: it comes back, and its average velocity is 0
    ((Real.cos 0, Real.sin 0) = (Real.cos (2 * Real.pi), Real.sin (2 * Real.pi)) ∧
      (Real.cos (2 * Real.pi) - Real.cos 0) / (2 * Real.pi - 0) = 0 ∧
      (Real.sin (2 * Real.pi) - Real.sin 0) / (2 * Real.pi - 0) = 0) ∧
    -- its velocity has the length 1 at every moment, so it is never 0
    (∀ t : ℝ, HasDerivAt Real.cos (-Real.sin t) t ∧ HasDerivAt Real.sin (Real.cos t) t ∧
      √((-Real.sin t) ^ 2 + Real.cos t ^ 2) = 1 ∧ (-Real.sin t, Real.cos t) ≠ (0, 0)) ∧
    -- each coordinate for itself has a moment inside with the slope 0
    (∃ t ∈ Ioo 0 (2 * Real.pi), -Real.sin t = 0) ∧ ∃ t ∈ Ioo 0 (2 * Real.pi), Real.cos t = 0 := by
  have pp := Real.pi_pos
  refine ⟨?_, by simp, fun t => ⟨Real.hasDerivAt_cos t, Real.hasDerivAt_sin t, ?_, ?_⟩,
    ⟨Real.pi, ⟨pp, by linarith⟩, by simp⟩, ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, by simp⟩⟩
  · intro a b ab f f' g g' cf cg df dg
    refine ⟨⟨by ring, by ring⟩, ?_⟩
    obtain ⟨t, ht, e⟩ := Arche.Lessons.Derivatives.MeanValue.two ab cf
      (fun t ht => (df t ht).differentiableAt) cg (fun t ht => (dg t ht).differentiableAt)
    rw [(df t ht).deriv, (dg t ht).deriv] at e
    refine ⟨t, ht, e, fun ne => ?_⟩
    by_cases hg : g b - g a = 0
    · have hf : f b - f a ≠ 0 := fun hf =>
        ne (Prod.ext (sub_eq_zero.1 hg).symm (sub_eq_zero.1 hf).symm)
      refine ⟨f' t / (f b - f a), ?_⟩
      rw [hg, zero_mul] at e
      ext
      · simp [hg, (mul_eq_zero.1 e).resolve_left hf]
      · simp [hf]
    · refine ⟨g' t / (g b - g a), ?_⟩
      ext
      · simp [hg]
      · simp only [Prod.smul_mk, smul_eq_mul]
        field_simp
        linarith
  · rw [neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · intro h
    rw [Prod.mk.injEq] at h
    have := Real.sin_sq_add_cos_sq t
    rw [neg_eq_zero.1 h.1, h.2] at this
    norm_num at this

end Arche.Developments.TwoCameras.Claim8

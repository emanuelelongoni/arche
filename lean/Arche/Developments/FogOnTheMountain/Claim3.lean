import Arche.Developments.FogOnTheMountain.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.ana.linearise.partials.fog-on-the-mountain`, stated in the
exercise "Two edges, two errors".
-/

namespace Arche.Developments.FogOnTheMountain.Claim3

open Filter Topology

/-- The claim `m3`. `px` and `py` are the partial derivatives on `U`. -/
theorem certificate {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (f px py : ℝ × ℝ → W)
    (hx : ∀ x y, (x, y) ∈ U → HasPartialX f x y (px (x, y)))
    (hy : ∀ x y, (x, y) ∈ U → HasPartialY f x y (py (x, y)))
    {a b : ℝ} (hab : (a, b) ∈ U)
    (cx : ContinuousWithinAt px U (a, b)) (cy : ContinuousWithinAt py U (a, b)) :
    -- the two edges lie in `U`, and their errors are small
    (∀ ε > 0, ∃ δ > 0, ∀ h k : ℝ, |h| < δ → |k| < δ →
      (∀ s, |s| ≤ |h| → (a + s, b) ∈ U) ∧ (∀ s, |s| ≤ |k| → (a + h, b + s) ∈ U) ∧
      ‖f (a + h, b + k) - f (a + h, b) - k • py (a, b)‖ ≤ ε * |k| ∧
      ‖f (a + h, b) - f (a, b) - h • px (a, b)‖ ≤ ε * |h| ∧
      ‖f (a + h, b + k) - f (a, b) - (h • px (a, b) + k • py (a, b))‖ ≤ ε * (|h| + |k|)) ∧
    -- `f` is differentiable, and this is the derivative
    ∃ D : ℝ × ℝ →L[ℝ] W, HasFDerivAt f D (a, b) ∧
      ∀ h k : ℝ, D (h, k) = h • px (a, b) + k • py (a, b) := by
  have E : ∀ ε > 0, ∃ δ > 0, ∀ h k : ℝ, |h| < δ → |k| < δ →
      (∀ s, |s| ≤ |h| → (a + s, b) ∈ U) ∧ (∀ s, |s| ≤ |k| → (a + h, b + s) ∈ U) ∧
      ‖f (a + h, b + k) - f (a + h, b) - k • py (a, b)‖ ≤ ε * |k| ∧
      ‖f (a + h, b) - f (a, b) - h • px (a, b)‖ ≤ ε * |h| := by
    intro ε he
    have near : ∀ᶠ v in 𝓝 (a, b), v ∈ U ∧ ‖px v - px (a, b)‖ ≤ ε ∧ ‖py v - py (a, b)‖ ≤ ε := by
      have n := hU.mem_nhds hab
      refine (hU.eventually_mem hab).and (.and ?_ ?_)
      · exact ((cx.continuousAt n).eventually (Metric.ball_mem_nhds _ he)).mono
          fun v hv => (mem_ball_iff_norm.mp hv).le
      · exact ((cy.continuousAt n).eventually (Metric.ball_mem_nhds _ he)).mono
          fun v hv => (mem_ball_iff_norm.mp hv).le
    obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.mp near
    have at_ (s r : ℝ) (hs : |s| < δ) (hr : |r| < δ) := @hδ (a + s, b + r) (by
      rw [dist_eq_norm, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
      exact max_lt hs hr)
    have at0 (s : ℝ) (hs : |s| < δ) := at_ s 0 hs (by simpa using d0)
    simp only [add_zero] at at0
    refine ⟨δ, d0, fun h k hh hk => ⟨fun s hs => (at0 s (hs.trans_lt hh)).1,
      fun s hs => (at_ h s hh (hs.trans_lt hk)).1, ?_, ?_⟩⟩
    · have := edge (g := fun s => f (a + h, b + s)) (q := fun s => py (a + h, b + s))
        (w := py (a, b)) (t := k) (ε := ε)
        (fun s hs => (hasPartialY_iff.mp
          (hy _ _ (at_ h s hh (hs.trans_lt hk)).1)).comp_const_add b s)
        (fun s hs => (at_ h s hh (hs.trans_lt hk)).2.2)
      simpa using this
    · have := edge (g := fun s => f (a + s, b)) (q := fun s => px (a + s, b))
        (w := px (a, b)) (t := h) (ε := ε)
        (fun s hs => (hasPartialX_iff.mp
          (hx _ _ (at0 s (hs.trans_lt hh)).1)).comp_const_add a s)
        (fun s hs => (at0 s (hs.trans_lt hh)).2.1)
      simpa using this
  refine ⟨fun ε he => ?_, lin (px (a, b)) (py (a, b)), hasFDerivAt_of_edges fun ε he => ?_,
    lin_apply _ _⟩
  · obtain ⟨δ, d0, H⟩ := E ε he
    refine ⟨δ, d0, fun h k hh hk => ?_⟩
    obtain ⟨u1, u2, e2, e1⟩ := H h k hh hk
    refine ⟨u1, u2, e2, e1, ?_⟩
    have e : f (a + h, b + k) - f (a, b) - (h • px (a, b) + k • py (a, b)) =
        (f (a + h, b + k) - f (a + h, b) - k • py (a, b)) +
          (f (a + h, b) - f (a, b) - h • px (a, b)) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (by linarith)
  · obtain ⟨δ, d0, H⟩ := E ε he
    exact ⟨δ, d0, fun h k hh hk => (H h k hh hk).2.2⟩

end Arche.Developments.FogOnTheMountain.Claim3

import Arche.Developments.FogOnTheMountain.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.ana.linearise.partials.fog-on-the-mountain`, stated in the
section "Along the edges".
-/

namespace Arche.Developments.FogOnTheMountain.Claim4

/-- The claim `m4`. -/
theorem certificate :
    -- the quotient that the text calculates, and its limit
    (∀ y t : ℝ, y ≠ 0 → t ≠ 0 →
      (ground (t, y) - ground (0, y)) / t = y / (t ^ 2 + y ^ 2)) ∧
    (∀ y : ℝ, y ≠ 0 → HasPartialX ground 0 y (1 / y)) ∧
    HasPartialX ground 0 0 0 ∧
    -- it passes every bound at points `(0, y)` as near to the tent as one likes
    (∀ δ > 0, ∀ M : ℝ, ∃ y : ℝ, 0 < y ∧ y < δ ∧ M < 1 / y) ∧
    -- so the partial derivative in `x`, as a function on the plane, is bounded near the tent by no
    -- number, and it is not continuous there
    (∀ px : ℝ × ℝ → ℝ, (∀ a b, HasPartialX ground a b (px (a, b))) →
      (∀ δ > 0, ∀ M : ℝ, ∃ v, dist v (0, 0) < δ ∧ M < |px v|) ∧ ¬ ContinuousAt px (0, 0)) ∧
    -- the same for the partial derivative in `y`, at the points `(x, 0)`
    (∀ x t : ℝ, x ≠ 0 → t ≠ 0 →
      (ground (x, t) - ground (x, 0)) / t = x / (x ^ 2 + t ^ 2)) ∧
    (∀ x : ℝ, x ≠ 0 → HasPartialY ground x 0 (1 / x)) ∧
    HasPartialY ground 0 0 0 ∧
    (∀ py : ℝ × ℝ → ℝ, (∀ a b, HasPartialY ground a b (py (a, b))) →
      (∀ δ > 0, ∀ M : ℝ, ∃ v, dist v (0, 0) < δ ∧ M < |py v|) ∧ ¬ ContinuousAt py (0, 0)) := by
  have axis (y : ℝ) (hy : y ≠ 0) : HasPartialX ground 0 y (1 / y) := by
    convert ground_partialX (x := 0) (y := y) (by simpa using hy) using 1
    field_simp
    ring
  have axis' (x : ℝ) (hx : x ≠ 0) : HasPartialY ground x 0 (1 / x) := by
    convert ground_partialY (x := x) (y := 0) (by simpa using hx) using 1
    field_simp
    ring
  -- a function that passes every bound near the tent is not continuous there
  have jump (p : ℝ × ℝ → ℝ) (unb : ∀ δ > 0, ∀ M : ℝ, ∃ v, dist v (0, 0) < δ ∧ M < |p v|) :
      ¬ ContinuousAt p (0, 0) := fun h => by
    obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.mp
      (h.abs.eventually (gt_mem_nhds (lt_add_one |p (0, 0)|)))
    obtain ⟨v, hv, hM⟩ := unb δ d0 (|p (0, 0)| + 1)
    exact lt_asymm hM (hδ hv)
  have large (δ : ℝ) (hδ : 0 < δ) (M : ℝ) : ∃ y : ℝ, 0 < y ∧ y < δ ∧ M < 1 / y := by
    obtain ⟨y, y0, hy⟩ := exists_between (show 0 < min δ (1 / (|M| + 1)) by positivity)
    refine ⟨y, y0, hy.trans_le (min_le_left _ _), ?_⟩
    have := (lt_one_div y0 (by positivity)).mp (hy.trans_le (min_le_right _ _))
    linarith [le_abs_self M]
  refine ⟨fun y t hy ht => ?_, axis, ground_tent.1, large, fun px hp => ?_, fun x t hx ht => ?_,
    axis', ground_tent.2, fun py hp => ?_⟩
  · have d : t ^ 2 + y ^ 2 ≠ 0 := by positivity
    rw [ground_eq, ground_eq]
    field_simp
    ring
  · have unb (δ : ℝ) (hδ : 0 < δ) (M : ℝ) : ∃ v, dist v (0, 0) < δ ∧ M < |px v| := by
      obtain ⟨y, y0, hy, hM⟩ := large δ hδ M
      refine ⟨(0, y), by simpa [Prod.dist_eq, abs_of_pos y0] using ⟨hδ, hy⟩, ?_⟩
      rw [(hp 0 y).unique (axis y y0.ne')]
      exact hM.trans_le (le_abs_self _)
    exact ⟨unb, jump px unb⟩
  · have d : x ^ 2 + t ^ 2 ≠ 0 := by positivity
    rw [ground_eq, ground_eq]
    field_simp
    ring
  · have unb (δ : ℝ) (hδ : 0 < δ) (M : ℝ) : ∃ v, dist v (0, 0) < δ ∧ M < |py v| := by
      obtain ⟨x, x0, hx, hM⟩ := large δ hδ M
      refine ⟨(x, 0), by simpa [Prod.dist_eq, abs_of_pos x0] using ⟨hx, hδ⟩, ?_⟩
      rw [(hp x 0).unique (axis' x x0.ne')]
      exact hM.trans_le (le_abs_self _)
    exact ⟨unb, jump py unb⟩

end Arche.Developments.FogOnTheMountain.Claim4

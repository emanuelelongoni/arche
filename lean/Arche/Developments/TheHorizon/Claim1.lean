import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.ana.near.completion.the-horizon`, stated in the opening.

In the coordinates `(right, forward, up)` the ground is `up = 0`, the eye is at `(0, 0, 1)` and the
pane is the plane `forward = 1`. A lamp may stand `a` to the right of the line straight ahead, and
to the left for `a < 0`; `a = 0` is the case of the claim.
-/

namespace Arche.Developments.TheHorizon.Claim1

/-- Space, with its usual distance. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The eye, at the height 1. -/
noncomputable def eye : Space := !₂[0, 0, 1]

/-- The point of the ground `s` ahead and `a` to the right (to the left for `a < 0`). -/
noncomputable def ground (a s : ℝ) : Space := !₂[a, s, 0]

/-- Its image on the pane, for `s ≥ 1`. (For `s = 0` there is none, and the formula means nothing.) -/
noncomputable def image (a s : ℝ) : Space := !₂[a / s, 1, 1 - 1 / s]

/-- The claim `m1`. -/
theorem certificate :
    -- the segment from the eye to the point of the ground meets the pane in the image only
    (∀ a s : ℝ, 1 ≤ s → ∀ q : Space,
      (q ∈ segment ℝ eye (ground a s) ∧ q 1 = 1) ↔ q = image a s) ∧
    -- the image of the `n`th lamp is `1/n` below the height of the eye
    (∀ (a : ℝ) (n : ℕ), 1 ≤ n → eye 2 - image a n 2 = 1 / n) ∧
    -- the distance of two images on the pane (the formula holds for all `s` and `t`, and means this for `s, t ≥ 1`)
    (∀ a s t : ℝ, dist (image a s) (image a t) = √(a ^ 2 + 1) * |1 / s - 1 / t|) ∧
    -- straight ahead it is the difference of the depths
    (∀ s t : ℝ, dist (image 0 s) (image 0 t) = |1 / s - 1 / t|) := by
  have key (a s t : ℝ) : dist (image a s) (image a t) = √(a ^ 2 + 1) * |1 / s - 1 / t| := by
    rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
    congr 1
    simp only [image, Fin.sum_univ_three, Real.dist_eq, sq_abs, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨fun a s hs q => ?_, fun a n _ => ?_, key, fun s t => ?_⟩
  · have h0 : s ≠ 0 := by linarith
    rw [segment_eq_image']
    constructor
    · rintro ⟨⟨t, _, rfl⟩, h⟩
      have e : t * s = 1 := by simpa [eye, ground] using h
      have e' : t = 1 / s := by rw [eq_div_iff h0, e]
      subst e'
      ext j
      fin_cases j
      · simp [eye, ground, image]; ring
      · simp [eye, ground, image, h0]
      · simp [eye, ground, image]; ring
    · rintro rfl
      refine ⟨⟨1 / s, ⟨by positivity, (div_le_one (by linarith)).2 hs⟩, ?_⟩, by simp [image]⟩
      ext j
      fin_cases j
      · simp [eye, ground, image]; ring
      · simp [eye, ground, image, h0]
      · simp [eye, ground, image]; ring
  · simp [eye, image]
  · rw [key]; simp

end Arche.Developments.TheHorizon.Claim1

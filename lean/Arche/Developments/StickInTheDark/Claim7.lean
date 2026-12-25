import Arche.Lessons.First.W5Operators.Transpose

set_option autoImplicit false

namespace Arche.Developments.StickInTheDark.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.operators.dual-norm.stick-in-the-dark`, the exercise
"The same norm". The honest `g` that shows the full length of `T x` comes from the certificate of
`ana.operators.dual-norm`.
-/

open Arche.Lessons.First.W5Operators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `|(T* g) x| = |g (T x)| ≤ ‖g‖ ‖T‖ ‖x‖`. -/
theorem value_le (T : V →L[ℝ] W) (g : StrongDual ℝ W) (x : V) :
    |g (T x)| ≤ ‖T‖ * ‖g‖ * ‖x‖ :=
  calc |g (T x)| ≤ ‖g‖ * ‖T x‖ := g.le_opNorm _
    _ ≤ ‖g‖ * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg g)
    _ = ‖T‖ * ‖g‖ * ‖x‖ := by ring

/-- The claim `m7`. -/
theorem certificate (T : V →L[ℝ] W) :
    ∃ T' : StrongDual ℝ W →L[ℝ] StrongDual ℝ V,
      -- `T* g` is `g` after `T`
      (∀ g x, T' g x = g (T x)) ∧
      (∀ g, ‖T' g‖ ≤ ‖T‖ * ‖g‖) ∧
      -- for `T x ≠ 0` an honest `g` shows the full length of `T x`, and then the bounds of the page
      (∀ x, T x ≠ 0 → ∃ g : StrongDual ℝ W, ‖g‖ = 1 ∧ g (T x) = ‖T x‖ ∧
        ‖T x‖ ≤ ‖T' g‖ * ‖x‖ ∧ ‖T' g‖ ≤ ‖T'‖) ∧
      ‖T'‖ = ‖T‖ := by
  let T' := Transpose.transpose T
  have bound (g) : ‖T' g‖ ≤ ‖T‖ * ‖g‖ :=
    (T' g).opNorm_le_bound (by positivity) (value_le T g)
  have shows (x) (hx : T x ≠ 0) : ∃ g : StrongDual ℝ W, ‖g‖ = 1 ∧ g (T x) = ‖T x‖ ∧
      ‖T x‖ ≤ ‖T' g‖ * ‖x‖ ∧ ‖T' g‖ ≤ ‖T'‖ := by
    obtain ⟨g, ng, hg⟩ := DualNorm.exists_functional (𝕜 := ℝ) hx
    refine ⟨g, ng, hg, ?_, by simpa [ng] using T'.le_opNorm g⟩
    calc ‖T x‖ = T' g x := hg.symm
      _ ≤ ‖T' g‖ * ‖x‖ := (le_abs_self _).trans ((T' g).le_opNorm x)
  refine ⟨T', fun _ _ => rfl, bound, shows, le_antisymm
    (T'.opNorm_le_bound (norm_nonneg T) bound) (T.opNorm_le_bound (norm_nonneg T') fun x => ?_)⟩
  by_cases hx : T x = 0
  · rw [hx, norm_zero]
    positivity
  · obtain ⟨g, -, -, h1, h2⟩ := shows x hx
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))

end Arche.Developments.StickInTheDark.Claim7

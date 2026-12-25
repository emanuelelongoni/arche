import Arche.Lessons.First.W5Linearise.Lengths
import Arche.Lessons.First.W5Linearise.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m8` of `dev.ana.linearise.derivative.step-that-vanished`, parts 3 and 4 of
the problem "The slope of a length".
-/

namespace Arche.Developments.StepThatVanished.Claim8

open Arche.Lessons.First.W5Linearise Arche.Lessons.First.W5Linearise.Basic

/-- The length `max (|x|, |y|)` has a derivative at the point `p` of the plane. -/
def HasDerivative (p : ℝ × ℝ) : Prop :=
  ∃ A : ℝ × ℝ →L[ℝ] ℝ, IsDeriv ℝ (fun q : ℝ × ℝ => max |q.1| |q.2|) p A

/-- The claim `m8`. -/
theorem certificate :
    -- 3. differentiable exactly where `|x| ≠ |y|`
    (∀ x y : ℝ, HasDerivative (x, y) ↔ |x| ≠ |y|) ∧
    -- the slopes from the two sides at a point with `|x| = |y| ≠ 0`, if `x` is lengthened by `t`
    (∀ x y : ℝ, |x| = |y| → x ≠ 0 → ∀ t : ℝ, -|x| < t →
      |x + t * (x / |x|)| = |x| + t ∧
      (0 ≤ t → max |x + t * (x / |x|)| |y| = max |x| |y| + t) ∧
      (t ≤ 0 → max |x + t * (x / |x|)| |y| = max |x| |y|)) ∧
    -- 4. the points of length 1 without a derivative are the four corners
    {p : ℝ × ℝ | max |p.1| |p.2| = 1 ∧ ¬ HasDerivative p} =
      {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by
  have main : ∀ x y : ℝ, HasDerivative (x, y) ↔ |x| ≠ |y| := fun x y =>
    (exists_congr fun _ => isDeriv_iff_hasFDerivAt).trans (Lengths.part_c x y)
  refine ⟨main, fun x y h hx t ht => ?_, ?_⟩
  · have hs : x / |x| = 1 ∧ 0 < x ∨ x / |x| = -1 ∧ x < 0 := by
      rcases lt_or_gt_of_ne hx with h' | h'
      · exact Or.inr ⟨by rw [abs_of_neg h', div_neg, div_self hx], h'⟩
      · exact Or.inl ⟨by rw [abs_of_pos h', div_self hx], h'⟩
    have e := Lengths.abs_step hs ht
    refine ⟨e, fun h0 => ?_, fun h0 => ?_⟩
    · rw [e, ← h, max_self, max_eq_left (by linarith)]
    · rw [e, ← h, max_self, max_eq_right (by linarith)]
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, main, not_not, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← h2, max_self] at h1
      rw [h1] at h2
      rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl <;>
        rcases eq_or_eq_neg_of_abs_eq h2.symm with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

end Arche.Developments.StepThatVanished.Claim8

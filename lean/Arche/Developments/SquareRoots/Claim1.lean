import Arche.Lessons.Repairs.FalseNear

set_option autoImplicit false

namespace Arche.Developments.SquareRoots.Claim1

open Real Arche.Lessons.Repairs

/-!
Certificate for the claim `m1` of `dev.grp.sections.cocycle.square-roots`, stated in the opening and
in the section "Moving the mistake".

`Circle` is the group of the complex numbers of absolute value 1, and `Circle.exp θ` is the number
with the angle `θ`, in radians. The proofs are those of the lesson `FalseNear`.
-/

/-- `s` halves the angle, for the angle in `(-π, π]`. -/
def Halves (s : Circle → Circle) : Prop :=
  ∀ θ : ℝ, -π < θ → θ ≤ π → s (Circle.exp θ) = Circle.exp (θ / 2)

/-- Only one function halves the angle: the one of the lesson `FalseNear`. -/
theorem Halves.eq {s : Circle → Circle} (hs : Halves s) : s = FalseNear.s := by
  funext z
  obtain ⟨θ, ⟨⟨h1, h2⟩, rfl⟩, -⟩ := FalseNear.angle z
  rw [hs θ h1 h2, FalseNear.s_exp h1 h2]

/-- The claim `m1`. -/
theorem certificate :
    -- there is exactly one function that halves the angle, for the angle in `(-π, π]`
    (∃! s : Circle → Circle, Halves s) ∧
    ∀ s : Circle → Circle, Halves s →
      -- it chooses a square root of each number
      (∀ x, s x ^ 2 = x) ∧
      -- less than 90 degrees away from 1 the root of a product is the product of the roots
      (∀ θ φ : ℝ, -(π / 2) < θ → θ < π / 2 → -(π / 2) < φ → φ < π / 2 →
        s (Circle.exp θ * Circle.exp φ) = s (Circle.exp θ) * s (Circle.exp φ)) ∧
      -- in general it depends on the sum of the two angles
      (∀ θ φ : ℝ, -π < θ → θ ≤ π → -π < φ → φ ≤ π →
        ((-π < θ + φ ∧ θ + φ ≤ π) →
          s (Circle.exp θ) * s (Circle.exp φ) = s (Circle.exp θ * Circle.exp φ)) ∧
        ((π < θ + φ ∨ θ + φ ≤ -π) →
          s (Circle.exp θ) * s (Circle.exp φ) = -s (Circle.exp θ * Circle.exp φ) ∧
          s (Circle.exp θ) * s (Circle.exp φ) ≠ s (Circle.exp θ * Circle.exp φ))) := by
  refine ⟨⟨FalseNear.s, fun _ => FalseNear.s_exp, fun s hs => Halves.eq hs⟩, fun s hs => ?_⟩
  obtain rfl := hs.eq
  refine ⟨FalseNear.s_sq, fun θ φ h1 h2 h3 h4 => ?_, fun θ φ h1 h2 h3 h4 =>
    ⟨FalseNear.right ⟨h1, h2⟩ ⟨h3, h4⟩, fun h => ?_⟩⟩
  · exact (FalseNear.right_near _ ⟨θ, h1, h2, rfl⟩ _ ⟨φ, h3, h4, rfl⟩).symm
  · have hn : ¬(-π < θ + φ ∧ θ + φ ≤ π) := by
      rintro ⟨h5, h6⟩
      rcases h with h | h <;> linarith
    exact ⟨(FalseNear.wrong ⟨h1, h2⟩ ⟨h3, h4⟩ hn).2,
      fun e => hn ((FalseNear.right_iff ⟨h1, h2⟩ ⟨h3, h4⟩).1 e)⟩

end Arche.Developments.SquareRoots.Claim1

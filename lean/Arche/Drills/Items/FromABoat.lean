import Arche.Lessons.Physics.Collisions
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.FromABoat

open Arche.Lessons.Physics.Collisions

/-!
Certificates for the drills of
`library/drills/dev.phys.observers.elastic.from-a-boat.yaml`.
-/

/-- The total kinetic energy of two bodies on a line. -/
noncomputable def kinetic (m₁ m₂ v₁ v₂ : ℝ) : ℝ := 1 / 2 * m₁ * v₁ ^ 2 + 1 / 2 * m₂ * v₂ ^ 2

/-- The change of the total kinetic energy, for an observer who adds `u` to all velocities. The
velocities are `v₁, v₂` before and `v₁', v₂'` afterwards. -/
noncomputable def gain (m₁ m₂ v₁ v₂ v₁' v₂' u : ℝ) : ℝ :=
  kinetic m₁ m₂ (v₁' + u) (v₂' + u) - kinetic m₁ m₂ (v₁ + u) (v₂ + u)

/-- All observers who move steadily along the line find the same change. -/
def SameForAll (m₁ m₂ v₁ v₂ v₁' v₂' : ℝ) : Prop :=
  ∀ u u' : ℝ, gain m₁ m₂ v₁ v₂ v₁' v₂' u = gain m₁ m₂ v₁ v₂ v₁' v₂' u'

/-- The rule of the explanation: all find the same change exactly if the total momentum is kept. -/
theorem same_iff (m₁ m₂ v₁ v₂ v₁' v₂' : ℝ) :
    SameForAll m₁ m₂ v₁ v₂ v₁' v₂' ↔ m₁ * v₁ + m₂ * v₂ = m₁ * v₁' + m₂ * v₂' := by
  unfold SameForAll gain kinetic
  constructor
  · intro h
    linarith [h 0 1]
  · intro h u u'
    linear_combination (u' - u) * h

/-- Drill `dev.phys.observers.elastic.from-a-boat/which-are-possible`. In the cases 0, 1, 3 all
observers find the same change of the kinetic energy, in the cases 2 and 4 they do not.
Then the reasons: for all masses and velocities the change is the same for everybody exactly if the
momentum is the same before and after; the momenta are `0, 0`, `4, 4`, `7, 5`, `6, 6`, `4, 3`; in case 3
the energy grows from `6` to `18`, and everybody finds `12`; in case 2 it is `25/2` both times for the
observer who gives the numbers. -/
theorem which_are_possible :
    (SameForAll 2 1 1 (-2) 0 0 ∧ SameForAll 1 1 4 0 2 2 ∧ ¬ SameForAll 1 1 3 4 5 0 ∧
      SameForAll 3 1 2 0 0 6 ∧ ¬ SameForAll 1 1 4 0 0 3) ∧
    (∀ m₁ m₂ v₁ v₂ v₁' v₂' : ℝ, SameForAll m₁ m₂ v₁ v₂ v₁' v₂' ↔
      m₁ * v₁ + m₂ * v₂ = m₁ * v₁' + m₂ * v₂') ∧
    (((2 : ℝ) * 1 + 1 * -2 = 0 ∧ (2 : ℝ) * 0 + 1 * 0 = 0) ∧
      ((1 : ℝ) * 4 + 1 * 0 = 4 ∧ (1 : ℝ) * 2 + 1 * 2 = 4) ∧
      ((1 : ℝ) * 3 + 1 * 4 = 7 ∧ (1 : ℝ) * 5 + 1 * 0 = 5) ∧
      ((3 : ℝ) * 2 + 1 * 0 = 6 ∧ (3 : ℝ) * 0 + 1 * 6 = 6) ∧
      ((1 : ℝ) * 4 + 1 * 0 = 4 ∧ (1 : ℝ) * 0 + 1 * 3 = 3)) ∧
    (kinetic 3 1 2 0 = 6 ∧ kinetic 3 1 0 6 = 18 ∧ ∀ u, gain 3 1 2 0 0 6 u = 12) ∧
    (kinetic 1 1 3 4 = 25 / 2 ∧ kinetic 1 1 5 0 = 25 / 2) := by
  refine ⟨?_, same_iff, by norm_num, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [same_iff]; norm_num
  · norm_num [kinetic]
  · norm_num [kinetic]
  · intro u; unfold gain kinetic; ring
  · norm_num [kinetic]
  · norm_num [kinetic]

/-- Drill `dev.phys.observers.elastic.from-a-boat/three-and-two`. `V₁` and `V₂` are the velocities
afterwards. If momentum and kinetic energy are kept, then either nothing has changed or `V₁ = 0` and
`V₂ = 5`; and the second is the case exactly if the first body, which came from behind, has not passed
through the other, `V₁ ≤ V₂`. If momentum is kept and the bodies stick together, both have the velocity
`2`, and the kinetic energy falls from `25` to `10`, by `15`.
Then the reasons: the common velocity is `2`, and `0` and `5` are the velocities reflected in it. -/
theorem three_and_two :
    (∀ V₁ V₂ : ℝ, 3 * V₁ + 2 * V₂ = 3 * 4 + 2 * -1 → kinetic 3 2 V₁ V₂ = kinetic 3 2 4 (-1) →
      ((V₁, V₂) ≠ (4, -1) ↔ V₁ = 0 ∧ V₂ = 5) ∧ (V₁ ≤ V₂ ↔ V₁ = 0 ∧ V₂ = 5)) ∧
    (3 * 0 + 2 * 5 = (3 * 4 + 2 * -1 : ℝ) ∧ kinetic 3 2 0 5 = kinetic 3 2 4 (-1)) ∧
    (∀ V₁ V₂ : ℝ, V₁ = V₂ → 3 * V₁ + 2 * V₂ = 3 * 4 + 2 * -1 →
      V₁ = 2 ∧ V₂ = 2 ∧ kinetic 3 2 4 (-1) = 25 ∧ kinetic 3 2 V₁ V₂ = 10 ∧
        kinetic 3 2 4 (-1) - kinetic 3 2 V₁ V₂ = 15) ∧
    (common 3 2 4 (-1) = 2 ∧ reflect 3 2 4 (-1) = (0, 5) ∧ (2 * 2 - 4 : ℝ) = 0 ∧
      (2 * 2 - -1 : ℝ) = 5) := by
  have hc : common 3 2 4 (-1) = 2 := by norm_num [common]
  have hr : reflect 3 2 4 (-1) = (0, 5) := by rw [reflect, hc]; norm_num
  refine ⟨fun V₁ V₂ hp he => ?_, ⟨by norm_num, by norm_num [kinetic]⟩, ?_, hc, hr, by norm_num,
    by norm_num⟩
  · have hl : Lossless 3 2 4 (-1) V₁ V₂ := ⟨hp, by unfold kinetic at he; linarith⟩
    have h := ((elastic (by norm_num) (by norm_num) 4 (-1)).1 V₁ V₂).1 hl
    rw [hr, Prod.mk.injEq, Prod.mk.injEq] at h
    rw [Ne, Prod.mk.injEq]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rintro V₁ _ rfl hp
    obtain rfl : V₁ = 2 := by linarith
    norm_num [kinetic]

/-- Drill `dev.phys.observers.elastic.from-a-boat/truck`. The direction of the truck is positive: the
truck has the velocity `10` before and after, the ball `-2` before and `B` afterwards. Seen from the
truck a velocity is smaller by `10`. The ball leaves as fast as it came, seen from the truck, and it is
in front of the truck, so it does not go backwards for the driver: `0 ≤ B - 10`. The three speeds are
`12`, `12`, `22`, and the ball flies in the direction of the truck. In general, with the speeds `q` of
the ball and `T` of the truck, the ball has `q + 2T` afterwards. -/
theorem truck :
    (∀ B : ℝ, |B - 10| = |-2 - 10| → 0 ≤ B - 10 →
      |(-2 : ℝ) - 10| = 12 ∧ |B - 10| = 12 ∧ |B| = 22 ∧ 0 < B) ∧
    (∀ T q B : ℝ, 0 ≤ T → 0 ≤ q → |B - T| = |-q - T| → 0 ≤ B - T →
      |-q - T| = q + T ∧ B = T + (q + T) ∧ B = q + 2 * T) := by
  constructor
  · intro B h hB
    have e : |(-2 : ℝ) - 10| = 12 := by norm_num [abs_of_neg]
    rw [e] at h
    have h' := h
    rw [abs_of_nonneg hB] at h'
    obtain rfl : B = 22 := by linarith
    exact ⟨e, h, by norm_num, by norm_num⟩
  · intro T q B hT hq h hB
    have e : |-q - T| = q + T := by rw [abs_of_nonpos (by linarith)]; ring
    rw [e, abs_of_nonneg hB] at h
    exact ⟨e, by linarith, by linarith⟩

end Arche.Drills.Items.FromABoat

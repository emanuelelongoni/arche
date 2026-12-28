import Arche.Drills.Items.ThreeWays

set_option autoImplicit false

namespace Arche.Developments.ThreeWays.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.circle.degree.three-ways`, stated in the section "What is
allowed" after the box "Degrees add up".
-/

open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Degree
open Arche.Drills.Items.ThreeWays

/-- `six` is the list of the six factors `sin t`, `cos t`, `cos t + sin t - 1`, `cos t + sin t + 1`,
`1 + cos t - sin t`, `1 - cos t + sin t`. Each is irreducible in `T`, and none of them is another one
times a unit, or times a constant. Their zeros on the circle are, in the same order, `{0, π}`,
`{π/2, 3π/2}`, `{0, π/2}`, `{π, 3π/2}`, `{π/2, π}` and `{0, 3π/2}`. -/
theorem certificate :
    IsRing ∧
    six = ![sin 1, cos 1, cos 1 + sin 1 - 1, cos 1 + sin 1 + 1, 1 + cos 1 - sin 1,
      1 - cos 1 + sin 1] ∧
    (∀ i, Irreducible (six i)) ∧
    (∀ i j, i ≠ j → (¬ ∃ w : Trig, IsUnit w ∧ six j = w * six i) ∧
      ¬ ∃ r : ℝ, six j = r • six i) ∧
    quarter = ![{0, 2}, {1, 3}, {0, 1}, {2, 3}, {1, 2}, {0, 3}] ∧
    (∀ i, ∀ t ∈ Set.Ico 0 (2 * Real.pi),
      fn (six i) t = 0 ↔ ∃ q ∈ quarter i, t = (q : ℕ) * (Real.pi / 2)) := by
  obtain ⟨-, -, h1, h2, -, h3⟩ := double_angle
  have h4 (i j : Fin 6) (h : i ≠ j) : ¬ ∃ w : Trig, IsUnit w ∧ six j = w * six i := by
    rintro ⟨w, hw, e⟩
    exact h3 i j h ⟨hw.unit, by rw [e, mul_comm]; rfl⟩
  refine ⟨isRing, rfl, fun i => (h1 i).2, fun i j h => ⟨h4 i j h, ?_⟩, rfl, fun i t ht => ?_⟩
  · rintro ⟨r, e⟩
    have hr : r ≠ 0 := by
      rintro rfl
      exact (h1 j).2.ne_zero (by rw [e, zero_smul])
    exact h4 i j h ⟨_, (unit_iff _).mpr ⟨r, hr, rfl⟩, by rw [e, Algebra.smul_def]⟩
  · rw [← h2 i t ht, ← fn_apply, Complex.ofReal_eq_zero]

end Arche.Developments.ThreeWays.Claim4

import Arche.Lessons.First.W5Near.UnitBall

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.near.unit-ball.no-dents`, stated in the section
"A length is a shape": the caption on the star, and two rows of the table.

`UnitBall.star (x, y)` is `(√|x| + √|y|)²`, and `UnitBall.ball N` is the set of all `v` with
`N v ≤ 1`.
-/

open Arche.Lessons.First.W5Near
open UnitBall (ball)

/-- The claim `m5`. -/
theorem certificate :
    -- the star
    ((∀ x y : ℝ, UnitBall.star (x, y) = (√|x| + √|y|) ^ 2) ∧ (∀ v, UnitBall.star v = 0 ↔ v = 0) ∧
      (∀ (t : ℝ) (v : ℝ × ℝ), UnitBall.star (t • v) = |t| * UnitBall.star v) ∧
      UnitBall.star (1, 0) = 1 ∧ UnitBall.star (0, 1) = 1 ∧ UnitBall.star (1, 1) = 4) ∧
    -- two rows of the table, for every formula that is not negative and grows in proportion
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (N : V → ℝ), (∀ v, 0 ≤ N v) →
      (∀ (t : ℝ) (v : V), N (t • v) = |t| * N v) →
      -- a half-turn round `0` does not change the ball
      (∀ v, v ∈ ball N ↔ -v ∈ ball N) ∧
      -- only `0` has the length `0` if and only if the ball contains no whole line through `0`
      ((∀ v, N v = 0 → v = 0) ↔ ¬ ∃ v : V, v ≠ 0 ∧ ∀ t : ℝ, t • v ∈ ball N) := by
  obtain ⟨-, l2, l3⟩ := UnitBall.star_laws
  obtain ⟨s1, s2, s3, -⟩ := UnitBall.star_values
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨l2 v, ?_⟩, l3, s1, s2, s3⟩,
    fun V _ _ N hn hs => ⟨fun v => ?_, ?_⟩⟩
  · rintro rfl
    simp [UnitBall.star]
  · have : N (-v) = N v := by simpa using hs (-1) v
    change N v ≤ 1 ↔ N (-v) ≤ 1
    rw [this]
  · constructor
    · rintro h ⟨v, hv, hl⟩
      have pos : 0 < N v := lt_of_le_of_ne (hn v) fun e => hv (h v e.symm)
      -- the multiple `2/N(v)` of `v` has the length `2`
      have : N ((2 / N v) • v) ≤ 1 := hl _
      rw [hs, abs_of_pos (by positivity), div_mul_cancel₀ _ pos.ne'] at this
      norm_num at this
    · intro h v h0
      by_contra hv
      refine h ⟨v, hv, fun t => ?_⟩
      change N (t • v) ≤ 1
      rw [hs, h0, mul_zero]
      exact zero_le_one

end Arche.Developments.NoDents.Claim5

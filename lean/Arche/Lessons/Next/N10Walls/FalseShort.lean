import Arche.Lessons.Next.N10Walls.Cross
import Mathlib.Analysis.SpecificLimits.Normed

/-! A short list of corners does not give a short list of walls. -/

open Set Filter
namespace Arche.Lessons.Next.N10Walls.FalseShort
open Polytopes.Shared _root_.Arche.Lessons.Next.N10Walls.Cross

/-- For a given `c` one has `2^d > 2cd` for all large `d`. -/
lemma large (c : ℝ) : ∀ᶠ d : ℕ in atTop, c * (2 * d) < 2 ^ d := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1:ℝ) < 2)).const_mul (2 * c)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds one_pos)] with d h
  have p : (0:ℝ) < 2 ^ d := by positivity
  rw [pow_one, ← mul_div_assoc, div_lt_one p] at h
  linarith

/-- geo.walls.false-short.witness. The polytope `C = cross d` with its two numbers, the choice of
`d`, and the negation of the claim. -/
theorem false_short :
    (∀ d : ℕ, 1 ≤ d → IsPolytope (cross d) ∧ ((cross d).extremePoints ℝ).ncard = 2 * d ∧
      ∀ (m : ℕ) (a : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ), cross d = poly a b → 2 ^ d ≤ m) ∧
    (∀ c : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, 2 * c * d < 2 ^ d) ∧
    ¬ ∃ c : ℝ, ∀ (d : ℕ) (P : Set (Fin d → ℝ)), IsPolytope P →
      ∃ (m : ℕ) (a : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
        P = poly a b ∧ (m:ℝ) ≤ c * (P.extremePoints ℝ).ncard := by
  have walls (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (a : Fin m → (Fin d → ℝ) →ₗ[ℝ] ℝ) (b : Fin m → ℝ)
      (eq : cross d = poly a b) : 2 ^ d ≤ m := by simpa using many_walls hd eq
  refine ⟨fun d hd => ⟨cross_polytope d, vertices_card hd, walls d hd⟩, fun c => ?_, ?_⟩
  · obtain ⟨d₀, h⟩ := eventually_atTop.mp (large c)
    exact ⟨d₀, fun d hd => by linarith [h d hd]⟩
  · rintro ⟨c, all⟩
    obtain ⟨d, h, hd⟩ := ((large c).and (eventually_ge_atTop 1)).exists
    obtain ⟨m, a, b, eq, le⟩ := all d (cross d) (cross_polytope d)
    rw [vertices_card hd] at le
    have : (2:ℝ) ^ d ≤ m := by exact_mod_cast walls d hd m a b eq
    push_cast at le
    linarith

end Arche.Lessons.Next.N10Walls.FalseShort

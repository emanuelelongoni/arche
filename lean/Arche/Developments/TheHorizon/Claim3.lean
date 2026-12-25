import Arche.Lessons.First.W5Near.OnePoint

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.ana.near.completion.the-horizon`, stated in the section
"What colour is the horizon?". The space of the lamps is `OnePoint.X`, the set `{0, 1, 1/2, …}` is
`OnePoint.Y`, and `OnePoint.i` is the map `n ↦ 1/n`.
-/

namespace Arche.Developments.TheHorizon.Claim3

open Arche.Lessons.First.W5Near

/-- Bright and dark in turn: 1 for even `n`, and 0 for odd `n`. -/
noncomputable def turn (n : OnePoint.X) : ℝ := if Even n.1 then 1 else 0

/-- The claim `m3`. -/
theorem certificate :
    -- the distance, and the gap around each lamp
    (∀ m n : OnePoint.X, dist m n = |1 / (m.1 : ℝ) - 1 / (n.1 : ℝ)|) ∧
    (∀ m n : OnePoint.X, m ≠ n → 1 / (n.1 : ℝ) - 1 / ((n.1 : ℝ) + 1) ≤ dist m n) ∧
    (∀ n : OnePoint.X, 0 < 1 / (n.1 : ℝ) - 1 / ((n.1 : ℝ) + 1)) ∧
    -- every function on the lamps is continuous
    (∀ f : OnePoint.X → ℝ, Continuous f) ∧
    -- the larger space, and the map into it
    (OnePoint.Y = {0} ∪ Set.range fun n : OnePoint.X => 1 / (n.1 : ℝ)) ∧
    (∀ n, (OnePoint.i n : ℝ) = 1 / (n.1 : ℝ)) ∧
    -- `turn` is bounded, and nothing continuous continues it
    (∀ n, |turn n| ≤ 1) ∧
    ¬ ∃ F : OnePoint.Y → ℝ, Continuous F ∧ ∀ n, F (OnePoint.i n) = turn n := by
  have near (m n : OnePoint.X) (h : m ≠ n) :
      1 / (n.1 : ℝ) - 1 / ((n.1 : ℝ) + 1) ≤ dist m n := by
    rw [← OnePoint.gap_eq, dist_comm]
    exact OnePoint.gap_le h
  have pos (n : OnePoint.X) : 0 < 1 / (n.1 : ℝ) - 1 / ((n.1 : ℝ) + 1) := by
    rw [← OnePoint.gap_eq]
    exact OnePoint.gap_pos n
  refine ⟨OnePoint.dist_def, near, pos, fun f => ?_, rfl, fun _ => rfl, fun n => ?_, ?_⟩
  · -- a point closer to `n` than the gap is `n` itself
    refine Metric.continuous_iff.2 fun n ε he => ⟨_, pos n, fun m hm => ?_⟩
    have e : m = n := by
      by_contra h
      exact absurd (near m n h) (not_le.2 hm)
    rwa [e, dist_self]
  · unfold turn
    split_ifs <;> simp
  · rintro ⟨F, cF, e⟩
    -- the values would come closer than 1/2 to one number
    obtain ⟨M, hM⟩ := OnePoint.limit_of_extension cF e (1 / 2) (by norm_num)
    have h1 := hM ⟨2 * M + 2, by omega⟩ (by simp only; omega)
    have h2 := hM ⟨2 * M + 1, by omega⟩ (by simp only; omega)
    have e1 : turn ⟨2 * M + 2, by omega⟩ = 1 := ite_eq_left ⟨M + 1, by ring⟩
    have e2 : turn ⟨2 * M + 1, by omega⟩ = 0 :=
      ite_eq_right (Nat.not_even_iff_odd.2 ⟨M, rfl⟩)
    rw [e1, abs_lt] at h1
    rw [e2, abs_lt] at h2
    linarith [h1.2, h2.1]

end Arche.Developments.TheHorizon.Claim3

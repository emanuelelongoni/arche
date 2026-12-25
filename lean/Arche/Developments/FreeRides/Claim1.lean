import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FreeRides.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.operators.quotient.free-rides`, stated in the opening and
in the section "The cheapest walk".
-/

open Set

/-- The multiples of `(2, 1)`: the line of the tram through the market. -/
def line : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {(2, 1)}

/-- The house. -/
def house : ℝ × ℝ := (1, 3)

/-- The length for walks straight across. -/
noncomputable def euclid (v : ℝ × ℝ) : ℝ := √(v.1 ^ 2 + v.2 ^ 2)

/-- The length for walks along the grid. -/
def grid (v : ℝ × ℝ) : ℝ := |v.1| + |v.2|

/-- The length for walks in both directions at the same time. -/
def both (v : ℝ × ℝ) : ℝ := max |v.1| |v.2|

/-- The number `m` is the least length of a walk from the line to the house, and the walk from the
point `P` of the line is the only one of this length. -/
def Cheapest (N : ℝ × ℝ → ℝ) (m : ℝ) (P : ℝ × ℝ) : Prop :=
  IsLeast ((fun u => N (house - u)) '' line) m ∧
    P ∈ line ∧ ∀ u ∈ line, N (house - u) = m ↔ u = P

theorem mem_line {u : ℝ × ℝ} : u ∈ line ↔ ∃ t : ℝ, u = t • ((2, 1) : ℝ × ℝ) := by
  rw [line, Submodule.mem_span_singleton]
  exact exists_congr fun t => eq_comm

/-- It is enough to look at the numbers `t`. -/
theorem cheapest {N : ℝ × ℝ → ℝ} {m s : ℝ} (h : N (1 - s * 2, 3 - s) = m)
    (h' : ∀ t, t ≠ s → m < N (1 - t * 2, 3 - t)) :
    Cheapest N m (s • (2, 1)) := by
  have e : ∀ t : ℝ, house - t • ((2, 1) : ℝ × ℝ) = (1 - t * 2, 3 - t) := fun t => by
    simp [house]
  refine ⟨⟨⟨_, mem_line.2 ⟨s, rfl⟩, by simp only [e, h]⟩, ?_⟩, mem_line.2 ⟨s, rfl⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := mem_line.1 hu
    simp only [e]
    rcases eq_or_ne t s with rfl | ht
    · exact h.ge
    · exact (h' t ht).le
  · intro u hu
    obtain ⟨t, rfl⟩ := mem_line.1 hu
    refine ⟨fun a => ?_, fun a => by rw [a, e, h]⟩
    by_contra ht
    rw [e] at a
    exact (h' t fun c => ht (by rw [c])).ne' a

/-- The claim `m1`. -/
theorem certificate :
    -- on the map the way from the market to the house has the length `√10`
    euclid house = √10 ∧
    -- the points of the line are the `t(2,1)`
    (∀ u, u ∈ line ↔ ∃ t : ℝ, u = t • ((2, 1) : ℝ × ℝ)) ∧
    -- straight across the least length is `√5`, from the point `(2,1)` only
    Cheapest euclid √5 (2, 1) ∧
    -- along the grid it is `5/2`, from `(1,1/2)` only, straight south of the house
    Cheapest grid (5 / 2) (1, 1 / 2) ∧
    -- with the larger of the two numbers it is `5/3`, from `(8/3,4/3)` only
    Cheapest both (5 / 3) (8 / 3, 4 / 3) := by
  refine ⟨by norm_num [euclid, house], fun u => mem_line, ?_, ?_, ?_⟩
  · have := cheapest (N := euclid) (m := √5) (s := 1) (by norm_num [euclid]) fun t ht => by
      refine Real.sqrt_lt_sqrt (by norm_num) ?_
      have : 0 < (t - 1) ^ 2 := by have := sub_ne_zero.2 ht; positivity
      change 5 < (1 - t * 2) ^ 2 + (3 - t) ^ 2
      nlinarith
    simpa using this
  · have := cheapest (N := grid) (m := 5 / 2) (s := 1 / 2) (by norm_num [grid, abs_of_pos])
      fun t ht => by
        change 5 / 2 < |1 - t * 2| + |3 - t|
        rcases lt_or_gt_of_ne ht with h | h
        · linarith [le_abs_self (1 - t * 2), le_abs_self (3 - t)]
        · linarith [neg_le_abs (1 - t * 2), le_abs_self (3 - t)]
    convert this using 1
    norm_num
  · have := cheapest (N := both) (m := 5 / 3) (s := 4 / 3) (by norm_num [both, abs_of_pos])
      fun t ht => by
        change 5 / 3 < max |1 - t * 2| |3 - t|
        rcases lt_or_gt_of_ne ht with h | h
        · exact lt_max_of_lt_right (by linarith [le_abs_self (3 - t)])
        · exact lt_max_of_lt_left (by linarith [neg_le_abs (1 - t * 2)])
    convert this using 1
    norm_num

end Arche.Developments.FreeRides.Claim1

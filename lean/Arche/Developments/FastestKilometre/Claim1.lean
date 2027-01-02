import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FastestKilometre.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.cont.extreme.fastest-kilometre`, stated in
"The best one, if there is one". The runner is at the place `t ^ 2` at the time `t`, for `0 ≤ t ≤ 1`.
-/

/-- The average speeds between two times `u < v` of the run. -/
def speeds : Set ℝ :=
  {s | ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ s = (v ^ 2 - u ^ 2) / (v - u)}

theorem speed_eq {u v : ℝ} (h : u < v) : (v ^ 2 - u ^ 2) / (v - u) = u + v := by
  rw [div_eq_iff (by linarith)]
  ring

/-- The claim `m1`. The average speed is `u + v` and less than `2`; the least upper bound of the speeds
is `2`; no stretch has this speed. A whole number `N ≥ 1` that is at least as large as every whole
number satisfies `N ^ 2 ≤ N`, although `N ^ 2 > N` for every `N > 1`, so it is `1`. There is no such
number. -/
theorem certificate :
    (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → (v ^ 2 - u ^ 2) / (v - u) = u + v ∧ u + v < 2) ∧
    IsLUB speeds 2 ∧ 2 ∉ speeds ∧
    (∀ N : ℤ, 1 < N → N < N ^ 2) ∧
    (∀ N : ℤ, 1 ≤ N → (∀ n : ℤ, n ≤ N) → N ^ 2 ≤ N ∧ N = 1) ∧
    ¬ ∃ N : ℤ, ∀ n : ℤ, n ≤ N := by
  have sq : ∀ N : ℤ, 1 < N → N < N ^ 2 := fun N h => by nlinarith
  refine ⟨fun u v _ h hv => ⟨speed_eq h, by linarith⟩, ⟨?_, fun b hb => ?_⟩, ?_, sq,
    fun N h1 h => ⟨h _, ?_⟩, fun ⟨N, h⟩ => ?_⟩
  · rintro _ ⟨u, v, _, h, hv, rfl⟩
    rw [speed_eq h]
    linarith
  · -- the stretch from `u` to `1` has the speed `u + 1`
    by_contra! lt
    have hu : max 0 (b / 2) < 1 := max_lt one_pos (by linarith)
    have := hb ⟨max 0 (b / 2), 1, le_max_left _ _, hu, le_rfl, rfl⟩
    rw [speed_eq hu] at this
    linarith [le_max_right 0 (b / 2)]
  · rintro ⟨u, v, _, h, hv, e⟩
    rw [speed_eq h] at e
    linarith
  · by_contra ne
    exact (sq N (lt_of_le_of_ne h1 (Ne.symm ne))).not_ge (h _)
  · have := h (N + 1)
    omega

end Arche.Developments.FastestKilometre.Claim1

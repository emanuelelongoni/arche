import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FastestKilometre.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.cont.extreme.fastest-kilometre`: the runner who rests for a
minute at the start.
-/

open Set

/-- The claim `m6`. `T x` is the time at the point `x` of the race of two kilometres, and
`T (x + 1) - T x` the time for the kilometre that begins at `x`. -/
theorem certificate (T : ℝ → ℝ) (h0 : T 0 = 0) (h : ∀ x, 0 < x → x ≤ 2 → T x = 1 + 4 * x + x ^ 2) :
    T 1 - T 0 = 6 ∧
    (∀ x, 0 < x → x ≤ 1 → T (x + 1) - T x = 5 + 2 * x) ∧
    IsGLB ((fun x => T (x + 1) - T x) '' Icc 0 1) 5 ∧
    ¬ ∃ x ∈ Icc (0 : ℝ) 1, T (x + 1) - T x = 5 := by
  have a : T 1 - T 0 = 6 := by rw [h0, h 1 one_pos (by norm_num)]; norm_num
  have b : ∀ x, 0 < x → x ≤ 1 → T (x + 1) - T x = 5 + 2 * x := fun x x0 x1 => by
    rw [h _ (by linarith) (by linarith), h x x0 (by linarith)]
    ring
  have gt : ∀ x ∈ Icc (0 : ℝ) 1, 5 < T (x + 1) - T x := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | x0
    · rw [zero_add, a]; norm_num
    · rw [b x x0 hx.2]; linarith
  refine ⟨a, b, ⟨?_, fun c hc => ?_⟩, fun ⟨x, hx, e⟩ => (gt x hx).ne' e⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (gt x hx).le
  · by_contra! lt
    have m0 : 0 < min 1 ((c - 5) / 4) := lt_min one_pos (by linarith)
    have := hc ⟨_, ⟨m0.le, min_le_left _ _⟩, rfl⟩
    simp only [b _ m0 (min_le_left _ _)] at this
    linarith [min_le_right 1 ((c - 5) / 4)]

end Arche.Developments.FastestKilometre.Claim6

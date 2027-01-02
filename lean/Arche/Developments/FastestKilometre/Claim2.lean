import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FastestKilometre.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.cont.extreme.fastest-kilometre`: the three examples after the
theorem on the largest value.
-/

open Set

/-- The function `f` on the set `D` has a largest value: it takes a value that no other exceeds. -/
def HasLargest (f : ℝ → ℝ) (D : Set ℝ) : Prop := ∃ x ∈ D, ∀ y ∈ D, f y ≤ f x

/-- The claim `m2`. None of the three functions has a largest value: `x` for `0 ≤ x < 1`; `x` on the
whole line; and the function on `[0, 1]` that is `x` for `x < 1` and `0` at `1`. -/
theorem certificate :
    ¬ HasLargest (fun x => x) (Ico 0 1) ∧
    ¬ HasLargest (fun x => x) univ ∧
    ∀ f : ℝ → ℝ, (∀ x, 0 ≤ x → x < 1 → f x = x) → f 1 = 0 → ¬ HasLargest f (Icc 0 1) := by
  refine ⟨?_, ?_, fun f hf h1 => ?_⟩
  · rintro ⟨x, ⟨h0, h1⟩, h⟩
    have : (x + 1) / 2 ≤ x := h ((x + 1) / 2) ⟨by linarith, by linarith⟩
    linarith
  · rintro ⟨x, -, h⟩
    have : x + 1 ≤ x := h (x + 1) (mem_univ _)
    linarith
  · rintro ⟨x, ⟨h0, hx⟩, h⟩
    rcases hx.lt_or_eq with lt | rfl
    · have := h ((x + 1) / 2) ⟨by linarith, by linarith⟩
      rw [hf _ (by linarith) (by linarith), hf x h0 lt] at this
      linarith
    · have := h (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [hf _ (by norm_num) (by norm_num), h1] at this
      norm_num at this

end Arche.Developments.FastestKilometre.Claim2

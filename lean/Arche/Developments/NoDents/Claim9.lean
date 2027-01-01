import Arche.Lessons.First.W5Near.Hexagon
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.near.unit-ball.no-dents`, stated in the problem
"Six kinds of steps".

`Hexagon.h (x, y)` is the largest of `|x|`, `|y|` and `|x - y|`. `Hexagon.Walk k p` says that one
comes from `(0,0)` to `p` with `k` steps, each of them `±(1,0)`, `±(0,1)` or `±(1,1)`.
-/

open Arche.Lessons.First.W5Near
open Arche.Lessons.First.W5Near.Hexagon

/-- The integer points of the square `|x|, |y| ≤ 10`. -/
def square : Finset (ℤ × ℤ) := Finset.Icc (-10) 10 ×ˢ Finset.Icc (-10) 10

theorem hInt_le {x y : ℤ} : hInt (x, y) ≤ 10 ↔
    (x, y) ∈ square.filter fun p => ¬ p.1 - p.2 > 10 ∧ ¬ p.2 - p.1 > 10 := by
  simp only [hInt, square, max_le_iff, abs_le, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc]
  omega

theorem h_le_ten : {p : ℤ × ℤ | h ((p.1 : ℝ), (p.2 : ℝ)) ≤ 10} =
    ↑(square.filter fun p => ¬ p.1 - p.2 > 10 ∧ ¬ p.2 - p.1 > 10) := by
  ext ⟨x, y⟩
  rw [Finset.mem_coe, ← hInt_le]
  change h (toPlane (x, y)) ≤ 10 ↔ _
  rw [h_toPlane]
  exact_mod_cast Iff.rfl

/-- The claim `m9`, with the count of the text: the square has `441` integer points, and the two triangles
that are cut off have `55` each. -/
theorem certificate :
    -- a norm on the plane
    ((∀ x y : ℝ, h (x, y) = max (max |x| |y|) |x - y|) ∧ NormMetric.IsNorm ℝ h) ∧
    -- the least number of steps
    (∀ x y : ℤ, IsLeast {r : ℝ | ∃ k : ℕ, (k : ℝ) = r ∧ Walk k (x, y)} (h ((x : ℝ), (y : ℝ)))) ∧
    -- the count
    (square.card = 441 ∧ (square.filter fun p => p.1 - p.2 > 10).card = 55 ∧
      (square.filter fun p => p.2 - p.1 > 10).card = 55) ∧
    {p : ℤ × ℤ | h ((p.1 : ℝ), (p.2 : ℝ)) ≤ 10}.ncard = 331 ∧
    -- these are the places within ten steps
    {p : ℤ × ℤ | h ((p.1 : ℝ), (p.2 : ℝ)) ≤ 10} = {p | ∃ k ≤ 10, Walk k p} := by
  have least := Hexagon.hexagon.2.2.2
  refine ⟨⟨fun _ _ => rfl, h_isNorm⟩, least, ⟨by decide +kernel, by decide +kernel,
    by decide +kernel⟩, ?_, ?_⟩
  · rw [h_le_ten, Set.ncard_coe_finset]
    decide +kernel
  · ext ⟨x, y⟩
    obtain ⟨⟨k, hk, w⟩, low⟩ := least x y
    constructor
    · intro hp
      have hp' : h ((x : ℝ), (y : ℝ)) ≤ 10 := hp
      rw [← hk] at hp'
      exact ⟨k, by exact_mod_cast hp', w⟩
    · rintro ⟨m, hm, w'⟩
      have : h ((x : ℝ), (y : ℝ)) ≤ m := low ⟨m, rfl, w'⟩
      exact this.trans (by exact_mod_cast hm)

end Arche.Developments.NoDents.Claim9

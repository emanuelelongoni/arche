import Arche.Developments.MissingBorder.Basic

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.line.supremum.the-missing-border`, stated in the section
"One demand", on the paper, on the other step in the margin and on the roots.
-/

/-- The claim `m6`. `K` is any ordered field that meets the demand. The proof of `s² = 2` and of
`s² = a` is `sq_of_isLUB` in `Basic.lean`: the step moves the bound. -/
theorem certificate {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (demand : ∀ S : Set K, S.Nonempty → BddAbove S → ∃ s, IsLUB S s) :
    -- the paper: 1 is in the set, 2 is an upper bound, there is a least one, and its square is 2
    ((1 : K) ∈ {x : K | 0 < x ∧ x ^ 2 < 2} ∧ (2 : K) ∈ upperBounds {x : K | 0 < x ∧ x ^ 2 < 2} ∧
      (∃ s, IsLUB {x : K | 0 < x ∧ x ^ 2 < 2} s) ∧
      ∀ s, IsLUB {x : K | 0 < x ∧ x ^ 2 < 2} s → s ^ 2 = 2) ∧
    -- the other step
    (∀ a s : K, 1 < a → 0 < s →
      a * (s + 1) / (s + a) - s = (a - s ^ 2) / (s + a) ∧
      (a * (s + 1) / (s + a)) ^ 2 - a = a * (a - 1) * (s ^ 2 - a) / (s + a) ^ 2) ∧
    -- it gives a root of every `a > 1` in the same way
    (∀ a : K, 1 < a → (∃ s, IsLUB {x : K | 0 < x ∧ x ^ 2 < a} s) ∧
      ∀ s, IsLUB {x : K | 0 < x ∧ x ^ 2 < a} s → 0 < s ∧ s ^ 2 = a) ∧
    -- for `0 < a < 1` a root of `1/a`, turned upside down, is a root of `a`, and there is one
    (∀ a : K, 0 < a → a < 1 →
      (∀ t : K, t ^ 2 = 1 / a → (1 / t) ^ 2 = a) ∧ ∃ t : K, 0 < t ∧ t ^ 2 = 1 / a) := by
  have ex : ∀ a : K, 1 < a → ∃ s, IsLUB (lower a) s := fun a ha =>
    demand _ ⟨1, one_mem_lower ha⟩ ⟨a, upper_bound (by linarith) (by nlinarith)⟩
  have pos : ∀ a s : K, 1 < a → IsLUB (lower a) s → 0 < s := fun a s ha h =>
    one_pos.trans_le (h.1 (one_mem_lower ha))
  refine ⟨⟨one_mem_lower one_lt_two, upper_bound two_pos (by norm_num), ex 2 one_lt_two,
      fun s h => sq_of_isLUB one_lt_two h⟩,
    fun a s ha hs => ⟨step_sub ha hs, step_sq_sub ha hs⟩,
    fun a ha => ⟨ex a ha, fun s h => ⟨pos a s ha h, sq_of_isLUB ha h⟩⟩,
    fun a h0 h1 => ⟨fun t ht => by rw [div_pow, ht]; simp, ?_⟩⟩
  have b : 1 < 1 / a := (one_lt_div h0).2 h1
  obtain ⟨s, h⟩ := ex _ b
  exact ⟨s, pos _ s b h, sq_of_isLUB b h⟩

end Arche.Developments.MissingBorder.Claim6

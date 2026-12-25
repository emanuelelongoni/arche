import Arche.Lessons.First.W2Structures.Signatures

set_option autoImplicit false

namespace Arche.Developments.WhichKeys.Claim3
open Arche.Lessons.First.W2Structures.Signatures
universe u

/-!
Certificate for the claim `m3` of `dev.alg.structures.homomorphisms.which-keys`, stated in the pause
on finite groups of the section "What is a part?".
-/

/-- The claim `m3`. `naturals` is the set of the integers `0, 1, 2, ...`. -/
theorem certificate :
    -- in a finite group some power `x ^ k` with `k ≥ 1` is the neutral element, and then `x` is its
    -- own inverse if `k = 1`, and otherwise the inverse is `x ^ (k - 1)`
    (∀ (G : Type u) [Group G] [Finite G] (x : G), ∃ k : ℕ, 1 ≤ k ∧ x ^ k = 1 ∧
      (k = 1 → x = 1 ∧ x⁻¹ = x) ∧ (k ≠ 1 → 1 ≤ k - 1 ∧ x⁻¹ = x ^ (k - 1))) ∧
    -- so a non-empty subset that is closed under the product contains the neutral element, and with
    -- each element its inverse
    (∀ (G : Type u) [Group G] [Finite G] (S : Set G), S.Nonempty →
      (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) → 1 ∈ S ∧ ∀ x ∈ S, x⁻¹ ∈ S) ∧
    -- in the integers the set of `0, 1, 2, ...` is not empty and closed under `+`, and it contains 1
    -- and not the inverse -1
    (naturals.Nonempty ∧ (∀ x ∈ naturals, ∀ y ∈ naturals, x + y ∈ naturals) ∧
      1 ∈ naturals ∧ -1 ∉ naturals) ∧
    -- none of the sums 1, 1 + 1, ... is 0
    ∀ k : ℕ, 1 ≤ k → k • (1 : ℤ) ≠ 0 := by
  refine ⟨fun G _ _ x => ⟨orderOf x, orderOf_pos x, pow_orderOf_eq_one x, fun h => ?_,
    fun h => ⟨?_, ?_⟩⟩, fun G _ _ S hne hS => ?_, ⟨⟨0, 0, rfl⟩, ?_, ⟨1, rfl⟩, ?_⟩, fun k hk => ?_⟩
  · have hx : x = 1 := orderOf_eq_one_iff.1 h
    exact ⟨hx, by simp [hx]⟩
  · have := orderOf_pos x
    omega
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
  · have hi := inv_closed S hS
    obtain ⟨x, hx⟩ := hne
    exact ⟨by simpa using hS x hx _ (hi x hx), hi⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a + b, Nat.cast_add a b⟩
  · rintro ⟨k, hk⟩
    omega
  · simp only [nsmul_eq_mul, mul_one]
    omega

end Arche.Developments.WhichKeys.Claim3

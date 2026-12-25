import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.CoinsAndDebts.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.exchange.double-sum.coins-and-debts`, stated in the
section 'A finite part that holds nearly everything'. The places form any set `ι`; for a table it is
the set of pairs `(j, k)`. The entries are real numbers or, as in the note of the text, vectors with
lengths in the place of sizes.
-/

open Finset

/-- The claim `m3`. -/
theorem certificate {ι V : Type*} [NormedAddCommGroup V] (a : ι → V)
    -- the sums of the sizes over finite sets of places have a common bound
    (hM : ∃ M : ℝ, ∀ F : Finset ι, ∑ p ∈ F, ‖a p‖ ≤ M) :
    -- they have a least upper bound `B`
    ∃ B : ℝ, IsLUB (Set.range fun F : Finset ι => ∑ p ∈ F, ‖a p‖) B ∧ ∀ ε > 0,
      -- some finite set has sizes with a sum of more than `B - ε`
      (∃ F₀ : Finset ι, B - ε < ∑ p ∈ F₀, ‖a p‖) ∧
      -- and for each such set `F₀`:
      ∀ F₀ : Finset ι, B - ε < ∑ p ∈ F₀, ‖a p‖ →
        -- every finite set disjoint from `F₀` has sizes with a sum less than `ε`,
        (∀ F : Finset ι, Disjoint F F₀ → ∑ p ∈ F, ‖a p‖ < ε) ∧
        -- every finite set that contains `F₀` has a sum less than `ε` away from that of `F₀`,
        (∀ F : Finset ι, F₀ ⊆ F → ‖∑ p ∈ F, a p - ∑ p ∈ F₀, a p‖ < ε) ∧
        -- and the sums of two such sets differ by less than `2ε`
        ∀ F F' : Finset ι, F₀ ⊆ F → F₀ ⊆ F' → ‖∑ p ∈ F, a p - ∑ p ∈ F', a p‖ < 2 * ε := by
  classical
  obtain ⟨M, hM⟩ := hM
  obtain ⟨B, hB⟩ := Real.exists_isLUB (Set.range_nonempty fun F : Finset ι => ∑ p ∈ F, ‖a p‖)
    ⟨M, by rintro _ ⟨F, rfl⟩; exact hM F⟩
  refine ⟨B, hB, fun ε hε => ⟨?_, fun F₀ h₀ => ?_⟩⟩
  · obtain ⟨_, ⟨F₀, rfl⟩, h, -⟩ := hB.exists_between (sub_lt_self B hε)
    exact ⟨F₀, h⟩
  have out : ∀ F : Finset ι, Disjoint F F₀ → ∑ p ∈ F, ‖a p‖ < ε := fun F hF => by
    have h : ∑ p ∈ F ∪ F₀, ‖a p‖ ≤ B := hB.1 ⟨F ∪ F₀, rfl⟩
    rw [sum_union hF] at h
    linarith
  have near : ∀ F : Finset ι, F₀ ⊆ F → ‖∑ p ∈ F, a p - ∑ p ∈ F₀, a p‖ < ε := fun F hF => by
    rw [← sum_sdiff hF, add_sub_cancel_right]
    exact (norm_sum_le _ _).trans_lt (out _ sdiff_disjoint)
  refine ⟨out, near, fun F F' hF hF' => ?_⟩
  have h := norm_sub_le_norm_sub_add_norm_sub (∑ p ∈ F, a p) (∑ p ∈ F₀, a p) (∑ p ∈ F', a p)
  rw [norm_sub_rev (∑ p ∈ F₀, a p)] at h
  linarith [near F hF, near F' hF']

end Arche.Developments.CoinsAndDebts.Claim3

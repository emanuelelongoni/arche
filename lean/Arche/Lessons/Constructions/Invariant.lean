import Arche.Lessons.Constructions.Ruler

/-! The opponent stays in a set, `geo.constructions.invariant`. -/

namespace Arche.Lessons.Constructions.Invariant
open Ruler

/-- `geo.constructions.invariant.proof`. Without a circle take `Γ = ∅`: then `onCircle` and
`denseCircle` hold trivially. -/
theorem invariant {Γ M : Set Pt} (dense : Dense M)
    (lines : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ∀ d ∈ M, a ≠ b → c ≠ d → Line a b ≠ Line c d →
      ∀ q, q ∈ Line a b → q ∈ Line c d → q ∈ M)
    (onCircle : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ∀ q ∈ Γ, q ∈ Line a b → q ∈ M)
    (denseCircle : Γ ⊆ closure (M ∩ Γ))
    {S : Set Pt} {p : Pt} (hS : S ⊆ M) (h : Con Γ S p) : p ∈ M := by
  induction h with
  -- Step 1: the rules (1), (2), (3).
  | mem h => exact hS h
  | cross ha hb hc hd ab cd ne h1 h2 _ ih =>
    exact ih (Set.insert_subset
      (lines _ (hS ha) _ (hS hb) _ (hS hc) _ (hS hd) ab cd ne _ h1 h2) hS)
  | round ha hb ab h1 h2 _ ih =>
    exact ih (Set.insert_subset (onCircle _ (hS ha) _ (hS hb) ab _ h2 h1) hS)
  -- Step 2: the rules (4), (5). The opponent chooses a point of `M`.
  | free o n _ ih =>
    obtain ⟨q, hq, hM⟩ := dense.inter_open_nonempty _ o n
    exact ih q hq (Set.insert_subset hM hS)
  | freeRound o n _ ih =>
    obtain ⟨r, hr, hΓ⟩ := n
    obtain ⟨q, hq, hM, hqΓ⟩ := mem_closure_iff.mp (denseCircle hΓ) _ o hr
    exact ih q ⟨hq, hqΓ⟩ (Set.insert_subset hM hS)

end Arche.Lessons.Constructions.Invariant

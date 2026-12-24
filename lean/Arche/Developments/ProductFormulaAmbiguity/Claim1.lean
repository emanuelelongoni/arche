import Arche.Developments.ProductFormulaAmbiguity.Shared
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Claim1

open Pointwise Shared

/-!
Certificate for the claim `m1` of `dev.grp.cosets.product-formula.ambiguity`, stated in the first
question to think about.

The nine sums in `ℤ/12` are counted by `decide`. For subgroups the proof is that of the reading:
from one way `(h, k)` of writing `y` the others are `(hx, x⁻¹k)`, one for each `x` in `H ∩ K`
(`Shared.ways_equiv` for `g = e`).
-/

/-- The claim `m1`. -/
theorem certificate :
    -- in `ℤ/12`: nine pairs, and the number of pairs with a given sum
    ((({0, 1, 2} : Finset (ZMod 12)) ×ˢ ({0, 1, 2} : Finset (ZMod 12))).card = 9 ∧
      ∀ c : ZMod 12,
        ((({0, 1, 2} : Finset (ZMod 12)) ×ˢ ({0, 1, 2} : Finset (ZMod 12))).filter
          fun p => p.1 + p.2 = c).card =
            if c = 0 then 1 else if c = 1 then 2 else if c = 2 then 3 else
              if c = 3 then 2 else if c = 4 then 1 else 0) ∧
    -- subgroups `H`, `K` of a finite group, and an element `y` of `HK`
    ∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G),
      ∀ y ∈ (H : Set G) * (K : Set G),
        Nat.card {p : H × K // (p.1 : G) * (p.2 : G) = y} = Nat.card ↥(H ⊓ K) := by
  refine ⟨⟨by decide, by decide⟩, fun G _ _ H K y hy => ?_⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := hy
  obtain ⟨e⟩ := ways_equiv (H := H) (K := K) (g := 1) (y := h * k)
    ⟨h, hh, k, hk, by rw [mul_one]⟩
  rw [meet_one] at e
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun p => ?_).trans e)
  rw [mul_one]

end Arche.Developments.ProductFormulaAmbiguity.Claim1

import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Arche.Developments.LagrangeEqualCosets.Claim3

open Pointwise

/-!
Certificate for the claim `m3` of `dev.grp.cosets.lagrange.equal-cosets`, stated in the section "The
sizes are the easy half" and in the question to think about in "From a relation".

`a +ᵥ S` is the translate `a + S`. It has as many elements as `S`, since adding `a` can be undone.
The rest is a finite check in `ℤ/4`.
-/

/-- The subset `{0, 1, 2}` of `ℤ/4`. -/
abbrev S : Set (ZMod 4) := {0, 1, 2}

theorem mem_translate (a x : ZMod 4) : x ∈ a +ᵥ S ↔ x - a = 0 ∨ x - a = 1 ∨ x - a = 2 := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rfl

/-- Different elements give different translates. -/
theorem injective {a b : ZMod 4} (e : a +ᵥ S = b +ᵥ S) : a = b := by
  have same : ∀ x : ZMod 4, (x - a = 0 ∨ x - a = 1 ∨ x - a = 2) ↔
      (x - b = 0 ∨ x - b = 1 ∨ x - b = 2) := fun x => by
    rw [← mem_translate, ← mem_translate, e]
  clear e
  revert a b
  decide

theorem card_translate (a : ZMod 4) : (a +ᵥ S).ncard = 3 := by
  have three : S.ncard = 3 := by
    have e : S = (({0, 1, 2} : Finset (ZMod 4)) : Set (ZMod 4)) := by simp
    rw [e, Set.ncard_coe_finset]
    decide
  rw [← three]
  exact Set.ncard_image_of_injective S (add_right_injective a)

/-- The claim `m3`. -/
theorem certificate :
    -- the four translates are pairwise different and have three elements each
    Nat.card (ZMod 4) = 4 ∧
    (∀ a b : ZMod 4, a ≠ b → a +ᵥ S ≠ b +ᵥ S) ∧
    (∀ a : ZMod 4, (a +ᵥ S).ncard = 3) ∧
    -- `S` and `1 + S` share exactly `1` and `2`
    S ∩ ((1 : ZMod 4) +ᵥ S) = {1, 2} ∧
    -- `a + S = b + S` is an equivalence relation, and the class of `a` is `{a}`
    Equivalence (fun a b : ZMod 4 => a +ᵥ S = b +ᵥ S) ∧
    ∀ a : ZMod 4, {b : ZMod 4 | a +ᵥ S = b +ᵥ S} = {a} := by
  refine ⟨Nat.card_zmod 4, fun a b ne e => ne (injective e), card_translate, ?_,
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, fun a => ?_⟩
  · ext x
    rw [Set.mem_inter_iff, mem_translate]
    show (x = 0 ∨ x = 1 ∨ x = 2) ∧ _ ↔ x = 1 ∨ x = 2
    revert x
    decide
  · ext b
    exact ⟨fun e => (injective e).symm, fun e => by rw [Set.mem_singleton_iff.1 e]; rfl⟩

end Arche.Developments.LagrangeEqualCosets.Claim3

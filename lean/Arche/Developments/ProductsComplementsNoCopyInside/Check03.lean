import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace Arche.Developments.ProductsComplementsNoCopyInside.Check03

set_option maxHeartbeats 4000000

-- Identify the quotient with parity.
def proj (x : ZMod 4) : ZMod 2 := x.val

theorem certificate :
    (∀ a b, proj (a+b) = proj a + proj b) ∧
    (∀ a, proj a = 0 ↔ a = 0 ∨ a = 2) ∧
    Function.Surjective proj ∧ ¬ Function.Injective proj ∧
    (∀ h, ∃ n, proj n = 0 ∧ h + n = h) ∧
    (∀ H : AddSubgroup (ZMod 4), ∀ h : H, addOrderOf h = addOrderOf (h : ZMod 4)) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · unfold Function.Surjective
    decide
  · exact fun inj => (by decide : (1 : ZMod 4) ≠ 3) (inj (by decide))
  · exact fun h => ⟨0, by decide, add_zero h⟩
  · exact fun H h => (addOrderOf_injective H.subtype Subtype.coe_injective h).symm

#print axioms certificate
end Arche.Developments.ProductsComplementsNoCopyInside.Check03

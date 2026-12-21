import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.OrderOfElement

namespace Arche.Lessons.Products.ComplementLiftsElementOrders

set_option maxHeartbeats 4000000

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

theorem certificate :
    (∀ H : Subgroup G, N.IsComplement' H → ∀ x : G ⧸ N,
      ∃ h : H, QuotientGroup.mk' N (h : G) = x ∧ orderOf (h : G) = orderOf x) ∧
    ((∃ x : G ⧸ N, ∀ g : G, QuotientGroup.mk' N g = x → orderOf g ≠ orderOf x) →
      ¬ ∃ H : Subgroup G, N.IsComplement' H) := by
  have step2 (H : Subgroup G) (c : N.IsComplement' H) (x : G ⧸ N) :
      ∃ h : H, QuotientGroup.mk' N (h : G) = x ∧ orderOf (h : G) = orderOf x := by
    let step1 : H ≃* G ⧸ N := c.symm.QuotientMulEquiv.symm
    obtain ⟨h, rfl⟩ := step1.surjective x
    exact ⟨h, rfl, (orderOf_injective H.subtype Subtype.coe_injective h).trans
      (step1.orderOf_eq h).symm⟩
  refine ⟨step2, ?_⟩
  -- Step 3
  rintro ⟨x, bad⟩ ⟨H, c⟩
  obtain ⟨h, hx, ho⟩ := step2 H c x
  exact bad h hx ho

#print axioms certificate
end Arche.Lessons.Products.ComplementLiftsElementOrders

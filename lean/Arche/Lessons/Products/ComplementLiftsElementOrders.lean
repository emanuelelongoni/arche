import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.OrderOfElement

namespace Arche.Lessons.Products.ComplementLiftsElementOrders

set_option maxHeartbeats 4000000

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

-- The two conditions on a complement: NH = G and N ∩ H = {e}.
def compl (N H : Subgroup G) := (∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n * h = g) ∧ N ⊓ H = ⊥

-- Step 1: the projection restricted to a complement is an isomorphism.
theorem step1 (H : Subgroup G) (c : compl N H) :
    ∃ f : H ≃* G ⧸ N, ∀ h : H, f h = QuotientGroup.mk' N (h : G) := by
  have c' : N.IsComplement' H :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr c.2)
      (Set.eq_univ_iff_forall.mpr fun g => by
        obtain ⟨n, hn, h, hh, e⟩ := c.1 g
        exact ⟨n, hn, h, hh, e⟩)
  exact ⟨c'.symm.QuotientMulEquiv.symm, fun _ => rfl⟩

-- Step 2: the one element of the complement in a coset has the order of the coset.
theorem step2 (H : Subgroup G) (c : compl N H) (x : G ⧸ N) :
    (∃! h : H, QuotientGroup.mk' N (h : G) = x) ∧
    ∀ h : H, QuotientGroup.mk' N (h : G) = x → orderOf (h : G) = orderOf x := by
  obtain ⟨f, hf⟩ := step1 N H c
  refine ⟨?_, ?_⟩
  · obtain ⟨h, hh⟩ := f.surjective x
    exact ⟨h, (hf h).symm.trans hh,
      fun k hk => f.injective (((hf k).trans hk).trans hh.symm)⟩
  · rintro h rfl
    rw [← hf h]
    exact (orderOf_injective H.subtype Subtype.coe_injective h).trans (f.orderOf_eq h).symm

theorem certificate :
    (∀ H : Subgroup G, compl N H → ∀ x : G ⧸ N,
      (∃! h : H, QuotientGroup.mk' N (h : G) = x) ∧
      ∀ h : H, QuotientGroup.mk' N (h : G) = x → orderOf (h : G) = orderOf x) ∧
    ((∃ x : G ⧸ N, ∀ g : G, QuotientGroup.mk' N g = x → orderOf g ≠ orderOf x) →
      ¬ ∃ H : Subgroup G, compl N H) := by
  refine ⟨step2 N, ?_⟩
  -- Step 3
  rintro ⟨x, bad⟩ ⟨H, c⟩
  obtain ⟨⟨h, hx, _⟩, ho⟩ := step2 N H c x
  exact bad h hx (ho h hx)

#print axioms certificate
end Arche.Lessons.Products.ComplementLiftsElementOrders

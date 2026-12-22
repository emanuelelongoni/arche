import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement

namespace Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check04

open scoped Pointwise

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
def C (a : G) : Set G := {x | QuotientGroup.mk' N x = QuotientGroup.mk' N a}

-- Count actual subsets, even at infinite index.
private theorem count :
    Nonempty ((G ⧸ N) ≃ Set.range (fun x : G => x • (N : Set G))) := by
  let f : G ⧸ N → Set G := fun y => {x | (x : G ⧸ N) = y}
  have h (x : G) : f ↑x = x • (N : Set G) := QuotientGroup.eq_class_eq_leftCoset N x
  have mem (y : G ⧸ N) : f y ∈ Set.range (fun x : G => x • (N : Set G)) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨x, (h x).symm⟩
  refine ⟨Equiv.ofBijective (fun y => (⟨f y, mem y⟩ : Set.range
    (fun x : G => x • (N : Set G)))) ⟨?_, ?_⟩⟩
  · intro y z e
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    have eq : f ↑x = f z := congrArg Subtype.val e
    have t : x ∈ f ↑x := rfl
    rw [eq] at t
    exact t
  · rintro ⟨_, x, rfl⟩
    exact ⟨↑x, Subtype.ext (h x)⟩

theorem certificate (a b : G) (k : ℤ) :
    C N a * C N b = C N (a*b) ∧
    (∀ x y z : G ⧸ N, x*y*z = x*(y*z)) ∧
    (a : G ⧸ N)^k = ↑(a^k) ∧
    ((a⁻¹ : G) : G ⧸ N) * a = 1 ∧ (a : G ⧸ N) * ↑(a⁻¹) = 1 ∧
    Nonempty ((G ⧸ N) ≃ Set.range (fun x : G => x • (N : Set G))) ∧
    Nat.card (G ⧸ N) = N.index ∧ ((a : G ⧸ N) = 1 ↔ a ∈ N) := by
  refine ⟨?_, mul_assoc, (map_zpow (QuotientGroup.mk' N) a k).symm,
    by simp, by simp, count N, rfl, QuotientGroup.eq_one_iff a⟩
  ext x
  change (∃ u ∈ C N a, ∃ v ∈ C N b, u*v = x) ↔ _
  unfold C
  simp only [Set.mem_ofPred_eq, map_mul]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [map_mul, hu, hv]
  · intro hx
    exact ⟨a, rfl, a⁻¹*x, by rw [map_mul, map_inv, hx, inv_mul_cancel_left],
      mul_inv_cancel_left _ _⟩

#print axioms certificate
end Arche.Developments.CosetsQuotientGroupCosetsFormAGroup.Check04

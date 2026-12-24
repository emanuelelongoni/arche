import Mathlib
import Arche.Lessons.Cosets.SubgroupProducts

namespace Arche.Lessons.Cosets.Statements.ProductFibres

open Arche.Lessons.Cosets.SubgroupProducts (productEqualityThroughOverlap)

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The multiplication map from pairs of subgroup elements to their product set. -/
def multiplyPair (H K : Subgroup G) (hk : H × K) :
    ((H : Set G) * (K : Set G) : Set G) :=
  ⟨(hk.1 : G) * hk.2, Set.mul_mem_mul hk.1.property hk.2.property⟩

private noncomputable def productFibreByOverlap (H K : Subgroup G) (h : H) (k : K) :
    (H ⊓ K : Subgroup G) ≃ {hk : H × K // multiplyPair H K hk = multiplyPair H K (h, k)} := by
  let transform (x : ↥(H ⊓ K)) : {hk : H × K // multiplyPair H K hk = multiplyPair H K (h, k)} :=
    ⟨(⟨(h : G) * x, H.mul_mem h.property x.property.1⟩,
      ⟨(x : G)⁻¹ * k, K.mul_mem (K.inv_mem x.property.2) k.property⟩),
      Subtype.ext (by simp [multiplyPair, mul_assoc])⟩
  apply Equiv.ofBijective transform
  constructor
  · intro x y heq
    have one : (h : G) * x = (h : G) * y :=
      congrArg (fun q : {hk : H × K // multiplyPair H K hk = multiplyPair H K (h, k)} =>
        (q.val.1 : G)) heq
    exact Subtype.ext (mul_left_cancel one)
  · intro y
    have eq : (h : G) * k = (y.val.1 : G) * y.val.2 :=
      (congrArg (fun z : ((H : Set G) * (K : Set G) : Set G) => z.val) y.property).symm
    obtain ⟨x, hx, hk⟩ := (productEqualityThroughOverlap h y.val.1 k y.val.2).mp eq
    exact ⟨x, Subtype.ext (Prod.ext (Subtype.ext hx.symm) (Subtype.ext hk.symm))⟩

/-- Source: grp.cosets.product-fibres. Cardinalities here may be infinite. -/
theorem productFibres (H K : Subgroup G) :
    (∀ (h h' : H) (k k' : K),
      (h : G) * k = (h' : G) * k' ↔
        ∃ x : ↥(H ⊓ K), (h' : G) = h * x ∧ (k' : G) = (x : G)⁻¹ * k) ∧
    (∀ z : ↥((H : Set G) * (K : Set G)),
      Cardinal.mk {p : H × K // multiplyPair H K p = z} = Cardinal.mk ↥(H ⊓ K)) := by
  refine ⟨productEqualityThroughOverlap, ?_⟩
  intro z
  obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp z.property
  have hz : multiplyPair H K (⟨h, hh⟩, ⟨k, hk⟩) = z := Subtype.ext eq
  rw [← hz]
  exact Cardinal.mk_congr (productFibreByOverlap H K ⟨h, hh⟩ ⟨k, hk⟩).symm

end Arche.Lessons.Cosets.Statements.ProductFibres

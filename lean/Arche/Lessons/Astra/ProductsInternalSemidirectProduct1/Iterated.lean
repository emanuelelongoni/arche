import Arche.Lessons.Products.InternalSemidirectProducts

namespace Arche.Lessons.Astra.ProductsInternalSemidirectProduct1.Iterated

open Arche.Lessons.Products.InternalSemidirectProducts
open Arche.Lessons.Homomorphisms.SecondIsomorphism
open scoped Pointwise

variable {G : Type*} [Group G]

theorem three (N H A B : Subgroup G) [N.Normal]
    (outer : internalFactorises N H) (meet : N ⊓ H = ⊥)
    (aIn : A ≤ H) (bIn : B ≤ H) (normal : (A.subgroupOf H).Normal)
    (inner : ∀ h : H, ∃ a : A, ∃ b : B, (a : G) * (b : G) = h)
    (disjoint : A ⊓ B = ⊥) :
    (↑(N ⊔ A) : Set G) = (N : Set G) * (A : Set G) ∧
    (N ⊔ A).Normal ∧ (N ⊔ A) ⊓ B = ⊥ ∧ internalFactorises (N ⊔ A) B ∧
    (N.subgroupOf (N ⊔ A)).Normal ∧
    N.subgroupOf (N ⊔ A) ⊓ A.subgroupOf (N ⊔ A) = ⊥ ∧
    internalFactorises (N.subgroupOf (N ⊔ A)) (A.subgroupOf (N ⊔ A)) ∧
    ∀ g : G, ∃! p : (N × A) × B, (p.1.1 : G) * (p.1.2 : G) * (p.2 : G) = g := by
  obtain ⟨hn,hb,full⟩ :=
    internalIteratedThreeConditions N H A B outer meet aIn bIn normal inner disjoint
  obtain ⟨hn',ha,full'⟩ := internalIteratedInnerConditions N H A aIn meet
  refine ⟨?_,hn,hb,full,hn',ha,full',
    internalIteratedUniqueTriple N H A B outer meet aIn bIn normal inner disjoint⟩
  rw [sup_comm, normalProductByProjectionIsJoin, normalProductPermutesByProjection]

/-- At each step the old group is normal only in the next group. The recursive
tuple and word append the new factor on the right, starting with the empty tuple. -/
theorem chain {k : ℕ} (C : InternalSemidirectChain k (⊤ : Subgroup G)) :
    (∀ g : G, ∃! p : internalChainTuple C, (internalChainWord C p : G) = g) ∧
    Nat.card G = internalChainOrderProduct C := by
  have bij := internalChainWordBijective C
  refine ⟨?_,Subgroup.card_top.symm.trans (internalChainOrder C)⟩
  intro g
  obtain ⟨p,hp⟩ := bij.2 ⟨g,Subgroup.mem_top g⟩
  exact ⟨p,congrArg Subtype.val hp,
    fun q hq => bij.1 ((Subtype.ext hq).trans hp.symm)⟩

theorem certificate : (type_of% (@three)) ∧ (type_of% (@chain)) := ⟨@three,@chain⟩

end Arche.Lessons.Astra.ProductsInternalSemidirectProduct1.Iterated

import Arche.Lessons.First.W2Structures.Isomorphisms
import Arche.Lessons.First.W2Structures.Signatures
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false

namespace Arche.Developments.OnceForAll.Claim5
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.Isomorphisms
open Arche.Lessons.First.W2Structures.Signatures (groupAlg groupSig sub_group)
universe u v

/-!
Certificate for the claim `m5` of `dev.alg.structures.first.once-for-all`, stated for groups in the
section "A part, seen through the heaps". `groupAlg G` is the group `G` with the keys product, inverse
and neutral element. `restrict α B` is the relation `α` between elements of `B`, and `enlarge α B` is
the union `B^α` of all classes that `B` touches.
-/

/-- A homomorphism of groups respects the three keys. -/
def groupHom {G : Type u} {K : Type v} [Group G] [Group K] (f : G →* K) :
    Hom (groupAlg G) (groupAlg K) where
  toFun := f
  map_op
    | .mul, _ => map_mul f _ _
    | .inv, _ => map_inv f _
    | .one, _ => map_one f

/-- The congruence "same coset of `N`". -/
def sameCoset {G : Type u} [Group G] (N : Subgroup G) [N.Normal] : Cong (groupAlg G) :=
  ker (groupHom (QuotientGroup.mk' N))

/-- `a N = b N` says that `a⁻¹ b` lies in `N`. -/
theorem sameCoset_rel {G : Type u} [Group G] (N : Subgroup G) [N.Normal] (a b : G) :
    (sameCoset N).rel a b ↔ a⁻¹ * b ∈ N := QuotientGroup.eq

/-- The claim `m5`. -/
theorem certificate (G : Type u) [Group G] (N H : Subgroup G) [N.Normal] :
    -- "same coset of `N`" is a congruence `α` on `G`, and the class of `a` is the coset `a N`
    ∃ (α : Cong (groupAlg G)) (B : Subalg (groupAlg G)),
      (∀ a b : G, α.rel a b ↔ ∃ n ∈ N, b = a * n) ∧ B.set = (H : Set G) ∧
      -- the union of the classes that meet `H` is the set of all products `h n`
      (enlarge α B).set = {x : G | ∃ h ∈ H, α.rel x h} ∧
      {x : G | ∃ h ∈ H, α.rel x h} = {x : G | ∃ h ∈ H, ∃ n ∈ N, x = h * n} ∧
      -- this set is a subgroup, the smallest one that contains `H` and `N`
      ((H ⊔ N : Subgroup G) : Set G) = {x : G | ∃ h ∈ H, ∃ n ∈ N, x = h * n} ∧
      -- the class of the neutral element inside `H` is the intersection of `H` and `N`
      {h : G | h ∈ H ∧ α.rel (1 : G) h} = (H : Set G) ∩ N ∧
      -- the general theorem says: `H`, divided by `α` inside `H`, is `HN`, divided by `α` inside `HN`,
      -- and the class of `b` goes to the class of `b`
      (∃ F : Hom (restrict α B).quotient (restrict α (enlarge α B)).quotient,
        Function.Bijective F ∧ ∀ b : B.alg, F ((restrict α B).proj b) =
          (restrict α (enlarge α B)).proj ⟨b.1, subset_enlarge α B b.2⟩) ∧
      -- in the language of groups: `H / (H ∩ N) ≅ HN / N`, and `h (H ∩ N)` goes to `h N`
      ∃ e : H ⧸ N.subgroupOf H ≃* (H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N),
        ∀ h : H, e (QuotientGroup.mk h) =
          QuotientGroup.mk (⟨h.1, le_sup_left (a := H) (b := N) h.2⟩ : (H ⊔ N : Subgroup G)) := by
  have rel : ∀ a b : G, (sameCoset N).rel a b ↔ ∃ n ∈ N, b = a * n := fun a b =>
    (sameCoset_rel N a b).trans
      ⟨fun h => ⟨a⁻¹ * b, h, (mul_inv_cancel_left a b).symm⟩, by
        rintro ⟨n, hn, rfl⟩
        rwa [inv_mul_cancel_left]⟩
  obtain ⟨B, hB⟩ := (sub_group G (H : Set G)).2 ⟨H, rfl⟩
  refine ⟨sameCoset N, B, rel, hB, ?_, ?_, ?_, ?_, (second _ B).2,
    QuotientGroup.quotientInfEquivProdNormalQuotient H N, fun _ => rfl⟩
  · change {x : G | ∃ h ∈ B.set, (sameCoset N).rel x h} = _
    rw [hB]
    rfl
  · ext x
    refine exists_congr fun h => and_congr_right fun _ => ?_
    exact ⟨fun k => (rel h x).1 ((sameCoset N).equiv.symm k),
      fun k => (sameCoset N).equiv.symm ((rel h x).2 k)⟩
  · ext x
    rw [Subgroup.mul_normal, Set.mem_mul]
    exact ⟨fun ⟨h, hh, n, hn, e⟩ => ⟨h, hh, n, hn, e.symm⟩,
      fun ⟨h, hh, n, hn, e⟩ => ⟨h, hh, n, hn, e.symm⟩⟩
  · ext h
    refine and_congr_right fun _ => (sameCoset_rel N 1 h).trans ?_
    rw [inv_one, one_mul]
    rfl

end Arche.Developments.OnceForAll.Claim5

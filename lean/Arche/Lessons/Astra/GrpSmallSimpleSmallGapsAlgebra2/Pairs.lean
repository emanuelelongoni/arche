import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Orders
import Arche.Lessons.Characters.CentralCharacter

/-! The involution class has one quarter of the elements. Step 4 counts ordered products directly. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Pairs

open Function Subgroup Representation Module Finset
open scoped Classical ComplexConjugate
open Arche.Lessons.Characters
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared

open Arche.Lessons.Characters.Shared (cl same coeff expand conjugate size_ne deg_ne)

open CentralCharacter (pairs)
variable {G : Type*} [Group G] [Fintype G] {t : G}

theorem size (sz : Nat.card (C t) = 4) :
    (cl (ConjClasses.mk t)).card * 4 = Nat.card G := by
  have e : (cl (ConjClasses.mk t) : Set G) = conjugatesOf t := by
    ext x
    change x ∈ cl (ConjClasses.mk t) ↔ IsConj t x
    simp only [cl,mem_filter,mem_univ,true_and,← ConjClasses.mk_eq_mk_iff_isConj]
    exact eq_comm
  have h := orbit t
  rwa [← e,Set.ncard_coe_finset,sz] at h

theorem two (ht : orderOf t = 2) (sz : Nat.card (C t) = 4)
    (iso : Nonempty (C t ≃* Klein)) (all : ∀ x : G, orderOf x = 2 → IsConj t x) :
    (pairs (ConjClasses.mk t) (ConjClasses.mk t) t).card = 2 := by
  let a : C t := ⟨t,memC t⟩
  let s := ((univ : Finset (C t)).erase 1).erase a
  have ne : a ≠ 1 := fun h => (orderOf_eq_prime_iff.mp ht).2 (congrArg Subtype.val h)
  have hc : s.card = 2 := by
    unfold s
    rw [card_erase_of_mem (by simp [ne]),card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_eq_nat_card,sz]
  have mem (x : G) : x ∈ cl (ConjClasses.mk t) ↔ orderOf x = 2 := by
    simp only [cl,mem_filter,mem_univ,true_and,ConjClasses.mk_eq_mk_iff_isConj]
    exact ⟨fun h => (order_conj h).trans ht, fun h => (all x h).symm⟩
  have crit (x y : G) : (x,y) ∈ pairs (ConjClasses.mk t) (ConjClasses.mk t) t ↔
      (orderOf x = 2 ∧ orderOf y = 2) ∧ x*y = t := by
    simp only [pairs,mem_filter,mem_product,mem]
  rw [← hc]
  symm
  apply card_bij (fun y _ => (t*y.val,y.val))
  · intro y hy
    obtain ⟨yt,y1,_⟩ := show y ≠ a ∧ y ≠ 1 ∧ y ∈ univ by simpa only [s,mem_erase] using hy
    have oy := Orders.in_S iso _ y.property (fun e => y1 (Subtype.ext e))
    have no : t*y.val ≠ 1 := fun h => yt (Subtype.ext
      ((inv_eq_of_mul_eq_one_right h).symm.trans (inv_self ht)))
    exact (crit _ _).mpr ⟨⟨Orders.in_S iso _ ((C t).mul_mem (memC t) y.property) no,oy⟩,
      by rw [mul_assoc,invol oy,mul_one]⟩
  · intro x _ y _ h
    exact Subtype.ext (congrArg Prod.snd h)
  · rintro ⟨x,y⟩ h
    obtain ⟨⟨ox,oy⟩,eq⟩ := (crit x y).mp h
    have prod : t*y = x := by rw [← eq,mul_assoc,invol oy,mul_one]
    have m : y ∈ C t := mem_centralizer_singleton_iff.mpr (comm_of_mul ht oy (prod ▸ ox))
    have yt : y ≠ t := fun k => (orderOf_eq_prime_iff.mp ox).2
      (prod.symm.trans (by rw [k,invol ht]))
    refine ⟨⟨y,m⟩,mem_erase.mpr ⟨fun e => yt (congrArg Subtype.val e),
      mem_erase.mpr ⟨fun e => (orderOf_eq_prime_iff.mp oy).2 (congrArg Subtype.val e),
        mem_univ _⟩⟩,Prod.ext prod rfl⟩

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Pairs

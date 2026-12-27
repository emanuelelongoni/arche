import Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers1.Lattice

namespace Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers2.Quotients

open ZooCyclicGroupsAndIntegers1.Lattice
open AddSubgroup

variable {n d : ℕ} [NeZero n]

def Explicit (N : AddSubgroup (ZMod n)) (m : ℕ) : Prop :=
  ∃ e : (ZMod n ⧸ N) ≃+ ZMod m,
    (∀ x : ZMod n, e (QuotientAddGroup.mk x) = (x.val : ZMod m)) ∧
    e (QuotientAddGroup.mk (1 : ZMod n)) = 1

theorem reduction (hd : d ∣ n) (N : AddSubgroup (ZMod n)) (size : Nat.card N = d) :
    Explicit N (n/d) := by
  have hm := Nat.div_dvd_of_dvd hd
  let f := (ZMod.castHom hm (ZMod (n/d))).toAddMonoidHom
  have eval (x : ZMod n) : f x = (x.val : ZMod (n/d)) := ZMod.cast_eq_val x
  have onto : Function.Surjective f := ZMod.castHom_surjective hm
  have ker : N = f.ker := by
    have e : N = H n d := by
      obtain ⟨k,hk,eq⟩ := least N
      rw [eq, card hk] at size
      rwa [← size]
    ext x
    rw [e, AddMonoidHom.mem_ker, eval, ZMod.natCast_eq_zero_iff]
    exact (killed hd x).1.trans (killed hd x).2
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f onto), eval,
    map_one (ZMod.castHom hm (ZMod (n/d)))⟩

lemma generator {G : Type*} [AddGroup G] (S : AddSubgroup G) [S.Normal] (x : G)
    (hx : ∀ y, y ∈ zmultiples x) :
    IsAddCyclic (G ⧸ S) ∧ ∀ z : G ⧸ S, z ∈ zmultiples (QuotientAddGroup.mk x : G ⧸ S) := by
  suffices h : ∀ z : G ⧸ S, z ∈ zmultiples (QuotientAddGroup.mk x : G ⧸ S) from
    ⟨⟨_,h⟩,h⟩
  intro z
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective S z
  obtain ⟨k,rfl⟩ := hx y
  exact ⟨k,(map_zsmul (QuotientAddGroup.mk' S) k x).symm⟩

theorem image (hd : d ∣ n) :
    (∀ S : AddSubgroup (ZMod n), S.Normal) ∧
    (IsAddCyclic (ZMod n ⧸ H n d) ∧
      ∀ z : ZMod n ⧸ H n d, z ∈ zmultiples (QuotientAddGroup.mk (1 : ZMod n) : ZMod n ⧸ H n d)) ∧
    Nat.card (ZMod n ⧸ H n d) = n/d ∧
    Nonempty ((ZMod n ⧸ H n d) ≃+ ZMod (n/d)) ∧ Explicit (H n d) (n/d) ∧
    (∀ (G : Type*) [AddGroup G] [IsAddCyclic G] (S : AddSubgroup G),
      ∃ _ : S.Normal, IsAddCyclic (G ⧸ S)) ∧
    (∀ S : AddSubgroup ℤ, IsAddCyclic (ℤ ⧸ S) ∧
      ∀ z : ℤ ⧸ S, z ∈ zmultiples (QuotientAddGroup.mk (1 : ℤ) : ℤ ⧸ S)) := by
  have gen := generator (H n d) 1 (fun y => by
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective y
    exact ⟨k, by simp⟩)
  have size : Nat.card (ZMod n ⧸ H n d) = n/d := by
    rw [← index_eq_card]
    have h := (H n d).index_mul_card
    rw [card hd, Nat.card_zmod] at h
    exact Nat.eq_div_of_mul_eq_left (positive hd).ne' h
  refine ⟨fun _ => inferInstance, gen, size, ?_, reduction hd _ (card hd), ?_, ?_⟩
  · have := gen.1
    exact ⟨addEquivOfAddCyclicCardEq (size.trans (Nat.card_zmod _).symm)⟩
  · intro G _ _ S
    let _ := IsAddCyclic.addCommGroup (α := G)
    have : S.Normal := inferInstance
    obtain ⟨x,hx⟩ := IsAddCyclic.exists_generator (α := G)
    exact ⟨this,(generator S x hx).1⟩
  · exact fun S => generator S 1 fun y => ⟨y, by simp⟩

end Arche.Lessons.Astra.ZooCyclicGroupsAndIntegers2.Quotients

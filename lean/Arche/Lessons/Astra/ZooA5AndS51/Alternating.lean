import Arche.Lessons.CertFour.PermSmall.Classes
import Arche.Lessons.CertFour.PermSmall.A5Census


namespace Arche.Lessons.Astra.ZooA5AndS51.Alternating

open Equiv Equiv.Perm Arche.Lessons.CertFour.PermSmall
open Shared Classes A5Census

abbrev G := A 5
abbrev d : G := ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩
abbrev e : G := ⟨swap 0 2 * swap 1 3, by rw [mem_alternatingGroup]; decide⟩
abbrev f : G := ⟨swap 0 3 * swap 1 2, by rw [mem_alternatingGroup]; decide⟩
abbrev r : G := ⟨c[0,1,2], by rw [mem_alternatingGroup]; decide⟩
abbrev C (a : G) := Subgroup.centralizer ({a} : Set G)

-- Restriction to even permutations is built into the quantifier over G.
lemma restrictC {a : G} {s : Finset G} {n : ℕ}
    (h : ∀ u : G, u.val * a.val = a.val * u.val ↔ u ∈ s)
    (hc : s.card = n) : (C a : Set G) = ↑s ∧ Nat.card (C a) = n := by
  have he : (C a : Set G) = ↑s := by
    ext u
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, Finset.mem_coe, ← h]
    exact ⟨fun p => congrArg Subtype.val p, fun p => Subtype.ext p⟩
  exact ⟨he,by change Nat.card ↥(C a : Set G) = _
               rw [he,Nat.card_coe_set_eq,Set.ncard_coe_finset,hc]⟩

lemma powers (a : G) (hx : Nat.card (C a) = orderOf a) : C a = Subgroup.zpowers a := by
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  rw [Nat.card_zpowers,hx]

lemma orbit (a : G) : (conjugatesOf a).ncard * Nat.card (C a) = 60 := by
  rw [← Subgroup.index_centralizer_eq_ncard]
  exact (C a).index_mul_card.trans card_A5

lemma inside {a : G} {m : Multiset ℕ} (h : typeA a = m) :
    conjugatesOf a ⊆ {y | typeA y = m} := by
  intro y hy
  obtain ⟨u,rfl⟩ := isConj_iff.mp (show IsConj a y from hy)
  exact (show (u.val * a.val * u.val⁻¹).cycleType = _ from cycleType_conj).trans h

lemma odd (u : Perm (Fin 5)) (hu : u * x.val * u⁻¹ = (x^2).val) : sign u = -1 :=
  ((Arche.Lessons.Permutations.ClassSplitting.cosetSigns x.val (x^2).val σ
    σ_carries).2 x_no_odd u hu.symm).trans (by decide)

theorem certificate :
    Nat.card G = 60 ∧ Nat.card (ConjClasses G) = 5 ∧ 60 = 1+15+20+12+12 ∧
    conjugatesOf (1 : G) = {1} ∧
    conjugatesOf d = {y | typeA y = {2,2}} ∧ conjugatesOf r = {y | typeA y = {3}} ∧
    (conjugatesOf d).ncard = 15 ∧ (conjugatesOf r).ncard = 20 ∧
    (conjugatesOf x).ncard = 12 ∧ (conjugatesOf (x^2)).ncard = 12 ∧
    conjugatesOf x ∪ conjugatesOf (x^2) = {y | typeA y = {5}} ∧
    (C d : Set G) = ↑({1,d,e,f} : Finset G) ∧ C r = Subgroup.zpowers r ∧ C x = Subgroup.zpowers x ∧
    Nat.card (C d) = 4 ∧ Nat.card (C r) = 3 ∧ Nat.card (C x) = 5 ∧
    x⁻¹ = x^4 ∧ IsConj x (x^4) ∧ ¬ IsConj x (x^2) ∧ ¬ IsConj x (x^3) ∧
    (x^2).val = c[0,2,4,1,3] ∧ (x^2).val = σ*x.val*σ⁻¹ ∧ sign σ = -1 ∧
    (∀ u : Perm (Fin 5), u * x.val * u⁻¹ = (x^2).val → sign u = -1) ∧
    (∀ y : G, orderOf y = 1 ∨ orderOf y = 2 ∨ orderOf y = 3 ∨ orderOf y = 5) ∧
    {y : G | orderOf y = 1}.ncard = 1 ∧ {y : G | orderOf y = 2}.ncard = 15 ∧
    {y : G | orderOf y = 3}.ncard = 20 ∧ {y : G | orderOf y = 5}.ncard = 24 ∧
    Subgroup.center G = ⊥ := by
  obtain ⟨ed,hd⟩ := restrictC (a := d) (s := {1,d,e,f}) (n := 4) (by decide +kernel) (by decide +kernel)
  obtain ⟨_,hr⟩ := restrictC (a := r) (s := {1,r,r^2}) (n := 3) (by decide +kernel) (by decide +kernel)
  obtain ⟨_,hx⟩ := restrictC (a := x) (s := {1,x,x^2,x^3,x^4}) (n := 5) (by decide +kernel) (by decide +kernel)
  obtain ⟨_,hx2⟩ := restrictC (a := x^2) (s := {1,x,x^2,x^3,x^4}) (n := 5) (by decide +kernel) (by decide +kernel)
  have cd := orbit d
  have cr := orbit r
  have cx := orbit x
  have cy := orbit (x^2)
  rw [hd] at cd
  rw [hr] at cr
  rw [hx] at cx
  rw [hx2] at cy
  have td : typeA d = {2,2} := by decide +kernel
  have tr : typeA r = {3} := by decide +kernel
  have tx : typeA x = {5} := by decide +kernel
  have ty : typeA (x^2) = {5} := by decide +kernel
  have ds := Set.eq_of_subset_of_ncard_le (inside td) (by
    rw [show {y : G | typeA y = {2,2}}.ncard = 15 by rw [A5Census.count]; decide +kernel]; omega)
  have rs := Set.eq_of_subset_of_ncard_le (inside tr) (by
    rw [show {y : G | typeA y = {3}}.ncard = 20 by rw [A5Census.count]; decide +kernel]; omega)
  have dis : Disjoint (conjugatesOf x) (conjugatesOf (x^2)) := by
    refine Set.disjoint_left.mpr fun y h k => not_conj2 ?_
    exact (show IsConj x y from h).trans (show IsConj (x^2) y from k).symm
  have xs := Set.eq_of_subset_of_ncard_le (Set.union_subset (inside tx) (inside ty)) (by
    rw [Set.ncard_union_eq dis, show {y : G | typeA y = {5}}.ncard = 24 by rw [A5Census.count]; decide +kernel]; omega)
  refine ⟨card_A5,table5.card,rfl,?_,ds,rs,by omega,by omega,by omega,by omega,xs,ed,
    powers _ (hr.trans ((order_type r).2.2.1.mpr tr).symm),
    powers _ (hx.trans ((order_type x).2.2.2.mpr tx).symm),hd,hr,hx,by decide +kernel,
    conj4,not_conj2,not_conj3,by decide +kernel,σ_carries,by decide,odd,orders,count1,count2,count3,count5,?_⟩
  · ext a
    change IsConj (1 : G) a ↔ a = 1
    simp [eq_comm]
  · refine eq_bot_iff.mpr fun a ha => ?_
    have small {k : G} (h : a ∈ conjugatesOf k) : (conjugatesOf k).ncard = 1 := by
      rw [(show IsConj k a from h).conjugatesOf_eq]
      suffices conjugatesOf a = {a} by rw [this,Set.ncard_singleton]
      ext y
      change IsConj a y ↔ y = a
      constructor
      · intro hy
        obtain ⟨u,rfl⟩ := isConj_iff.mp hy
        rw [Subgroup.mem_center_iff.mp ha u, mul_inv_cancel_right]
      · rintro rfl; exact IsConj.refl _
    rcases types a with h|h|h|h
    · exact Subtype.ext (cycleType_eq_zero.mp h)
    · have := small (k := d) (by rw [ds]; exact h)
      omega
    · have := small (k := r) (by rw [rs]; exact h)
      omega
    · have hu : a ∈ conjugatesOf x ∪ conjugatesOf (x^2) := by rw [xs]; exact h
      rcases hu with h|h <;> have := small h <;> omega

end Arche.Lessons.Astra.ZooA5AndS51.Alternating

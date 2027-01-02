import Arche.Lessons.Astra.ClassificationOrder2.Half
import Arche.Lessons.Homomorphisms.Isomorphisms
namespace Arche.Lessons.Astra.ClassificationOrder2.Table
open Shared Subgroup

abbrev S := Equiv.Perm (ZMod 3)
variable {G H : Type*} [Group G] [Group H] {t : ℕ}

lemma carry (e : G ≃* H) (h : Twist G 15 t) : Twist H 15 t := by
  obtain ⟨hg,ht,a,b,ha,hb,hc⟩ := h
  refine ⟨(Nat.card_congr e.symm.toEquiv).trans hg,ht,e a,e b,(e.orderOf_eq a).trans ha,
    (e.orderOf_eq b).trans hb,?_⟩
  simpa only [map_mul,map_inv,map_pow] using congrArg e hc

def ExistsRows : Prop :=
  Twist (C 30) 15 1 ∧ Twist (D 15) 15 14 ∧ Twist (C 5 × S) 15 11 ∧ Twist (C 3 × D 5) 15 4

lemma rows : ExistsRows := by
  refine ⟨Models.cyclic (m := 15) (by decide), Models.polygon (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide),?_,?_⟩
  · have h : Twist (C 5 × D 3) 15 11 := (Models.mix (m := 15) (t := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide)).2
    exact carry (MulEquiv.prodCongr (MulEquiv.refl _)
      Arche.Lessons.Homomorphisms.Isomorphisms.triangleNormalFormIsomorphism) h
  · exact (Models.mix (m := 15) (t := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide)).2

def Row (G : Type*) [Group G] (t : ℕ) : Prop :=
  (t = 1 ∧ Nonempty (G ≃* C 30)) ∨ (t = 14 ∧ Nonempty (G ≃* D 15)) ∨
  (t = 11 ∧ Nonempty (G ≃* (C 5 × S))) ∨ (t = 4 ∧ Nonempty (G ≃* (C 3 × D 5)))

lemma row_iff : Row G t ↔ Twist G 15 t := by
  obtain ⟨a,b,c,d⟩ := rows
  have odd : Odd 15 := by decide
  constructor
  · rintro (⟨rfl,⟨e⟩⟩ | ⟨rfl,⟨e⟩⟩ | ⟨rfl,⟨e⟩⟩ | ⟨rfl,⟨e⟩⟩)
    · exact carry e.symm a
    · exact carry e.symm b
    · exact carry e.symm c
    · exact carry e.symm d
  · intro h
    have ht := h.2.1
    have hs := Shared.square h
    have options : t = 1 ∨ t = 14 ∨ t = 11 ∨ t = 4 := by
      interval_cases t <;> first | decide | exfalso; exact absurd hs (by decide)
    rcases options with rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl,equivalent odd h a⟩
    · exact .inr (.inl ⟨rfl,equivalent odd h b⟩)
    · exact .inr (.inr (.inl ⟨rfl,equivalent odd h c⟩))
    · exact .inr (.inr (.inr ⟨rfl,equivalent odd h d⟩))

def Conclusion (G : Type*) [Group G] : Prop :=
  (∃ K : Subgroup G, Nat.card K = 15 ∧ IsCyclic K ∧ K.Normal ∧
    ∀ L : Subgroup G, Nat.card L = 15 → L = K) ∧
  ExistsRows ∧ (∃! t, Row G t) ∧
  ∀ t, Row G t →
    (∀ a b : G, orderOf a = 15 → orderOf b = 2 → b*a*b⁻¹ = a^t) ∧
    Nat.card (center G) = (if t = 1 then 30 else if t = 14 then 1 else if t = 11 then 5 else 3)

lemma classify (hg : Nat.card G = 30) (K : Subgroup G) (hk : Nat.card K = 15)
    (cy : IsCyclic K) (n : K.Normal) (u : ∀ L : Subgroup G, Nat.card L = 15 → L = K) :
    Conclusion G := by
  have odd : Odd 15 := by decide
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
  have ord : orderOf (K.subtype a) = 15 :=
    (orderOf_injective K.subtype K.subtype_injective a).trans (ha.trans hk)
  obtain ⟨t,ht,uniq⟩ := (Twists.hasTwist odd hg ord).2
  refine ⟨⟨K,hk,cy,n,u⟩,rows,⟨t,row_iff.mpr ht,fun s hs => uniq s (row_iff.mp hs)⟩,?_⟩
  intro s hs
  have h := row_iff.mp hs
  refine ⟨fun _ _ hx hy => Twists.acts odd h hx (Twists.outside odd hx hy),?_⟩
  rw [(Half.invariants (by decide) odd h).1]
  rcases hs with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

end Arche.Lessons.Astra.ClassificationOrder2.Table

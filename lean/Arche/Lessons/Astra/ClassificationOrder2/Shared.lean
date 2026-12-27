import Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Normal
import Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1.Repeat
import Arche.Lessons.Astra.ClassificationOrder2.Regular
namespace Arche.Lessons.Astra.ClassificationOrder2.Shared
open Subgroup Arche.Lessons.Astra.ClassificationOrders2pPqAndPSquared1
abbrev C (n : ℕ) := Multiplicative (ZMod n)
abbrev D := DihedralGroup
variable {G H : Type*} [Group G] [Group H] {a b : G} {m t : ℕ}

def Twist (G : Type*) [Group G] (m t : ℕ) : Prop :=
  Nat.card G = 2*m ∧ t < m ∧ ∃ a b : G, orderOf a = m ∧ orderOf b = 2 ∧ b*a*b⁻¹ = a^t

lemma disj (ho : Odd m) (ha : orderOf a = m) (hb : orderOf b = 2) :
    Disjoint (zpowers a) (zpowers b) := disjoint_of_coprime_natCard (by
  rw [Nat.card_zpowers,Nat.card_zpowers,ha,hb]
  exact Nat.coprime_two_right.mpr ho)

lemma equivalent (ho : Odd m) (h : Twist G m t) (h' : Twist H m t) : Nonempty (G ≃* H) := by
  obtain ⟨hg,ht,a,b,ha,hb,hc⟩ := h
  obtain ⟨hg',_,x,y,hx,hy,hc'⟩ := h'
  rw [mul_comm] at hg hg'
  rw [← zpow_natCast] at hc hc'
  exact ⟨(Normal.iso (by omega) (by decide) hg ha hb (disj ho ha hb) hc hg' hx hy
    (disj ho hx hy) hc' (Int.ModEq.refl _)).choose⟩

lemma square (h : Twist G m t) : t^2 ≡ 1 [MOD m] := by
  obtain ⟨_,_,a,b,ha,hb,hc⟩ := h
  rw [← zpow_natCast] at hc
  have f := (Repeat.congruence ha hc (by decide : 0 < 2)
    (by rw [← hb,pow_orderOf_eq_one])).1
  exact_mod_cast f

lemma cardC (n : ℕ) [NeZero n] : Nat.card (C n) = n := by
  rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]


end Arche.Lessons.Astra.ClassificationOrder2.Shared

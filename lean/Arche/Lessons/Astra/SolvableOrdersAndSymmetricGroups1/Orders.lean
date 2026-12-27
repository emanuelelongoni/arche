import Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty
import Arche.Lessons.Solvable.NonabelianSimpleSections
namespace Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Orders
open Arche.Lessons.Catalogue.Sylow.NoSimpleGroupBelowSixty
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.UnrefinableSeries
open Arche.Lessons.Solvable.NonabelianSimpleSections
open Group
universe u

lemma minimalSimple {G : Type u} [Group G] [Finite G] (bad : ¬ Group.IsSolvable G)
    (ih : ∀ (H : Type u) [Group H] [Finite H], Nat.card H ∣ Nat.card G →
      Nat.card H < Nat.card G → Group.IsSolvable H) : IsSimpleGroup G := by
  rcases subsingleton_or_nontrivial G with ht|ht
  · exact (bad (Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _)).elim
  constructor
  intro N _
  by_contra! h
  have a : Nat.card N < Nat.card G := by
    rw [← N.card_mul_index]
    exact lt_mul_of_one_lt_right Nat.card_pos (Subgroup.one_lt_index_of_ne_top h.2)
  have b : Nat.card (G ⧸ N) < Nat.card G := by
    rw [← N.card_mul_index,Subgroup.index_eq_card]
    exact lt_mul_of_one_lt_left Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr h.1)
  have := ih N N.card_subgroup_dvd_card a
  have := ih (G ⧸ N) N.card_quotient_dvd_card b
  exact bad (isSolvable_of_subgroup_quotient N)

theorem reduction (S : Set ℕ) (pos : ∀ m ∈ S, 0 < m)
    (divisors : ∀ m ∈ S, ∀ d : ℕ, d ∣ m → d ∈ S) :
    (∀ G : Type u, ∀ [Group G], Nat.card G ∈ S → Group.IsSolvable G) ↔
    (∀ G : Type u, ∀ [Group G] [IsSimpleGroup G], Nat.card G ∈ S →
      ∀ a b : G, a*b = b*a) := by
  constructor
  · intro h G _ _ m
    exact IsSimpleGroup.comm_iff_isSolvable.mpr (h G m)
  intro h G _ m
  have : Finite G := Nat.finite_of_card_ne_zero (pos _ m).ne'
  induction e : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    subst n
    by_contra bad
    have := minimalSimple bad (fun H _ _ dvd lt => ih _ lt H (divisors _ m _ dvd) inferInstance rfl)
    exact bad (Group.isSolvable_of_comm (h G m))

theorem factors (G : Type u) [Group G] [Finite G] (small : Nat.card G < 60) :
    Group.IsSolvable G := by
  obtain ⟨S,hS⟩ := exists_composition_by_descent G
  apply ((simple_sections G).2 inferInstance).1.mpr
  refine ⟨S,hS,?_⟩
  intro i
  obtain ⟨hn,hs⟩ := hS i
  have dvd := ((S.term i.succ).subgroupOf (S.term i.castSucc)).card_quotient_dvd_card.trans
    (S.term i.castSucc).card_subgroup_dvd_card
  exact ⟨hn,(order_by_order (G := Factor (S.term i.castSucc) (S.term i.succ))
    (lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos dvd) small)).1⟩

theorem minimal (G : Type u) [Group G] [Finite G] (small : Nat.card G < 60) :
    Group.IsSolvable G := by
  classical
  by_contra bad
  let P (n : ℕ) := ∃ H : Type u, ∃ _ : Group H, Finite H ∧ Nat.card H = n ∧ ¬ Group.IsSolvable H
  have ex : ∃ n, P n := ⟨_,G,_,inferInstance,rfl,bad⟩
  obtain ⟨H,inst,fin,e,b⟩ := Nat.find_spec ex
  have : IsSimpleGroup H := by
    apply minimalSimple b
    intro K _ _ _ lt
    by_contra contra
    exact Nat.find_min ex (lt.trans_eq e) ⟨K,_,inferInstance,rfl,contra⟩
  have lt : Nat.card H < 60 := by
    rw [e]
    exact lt_of_le_of_lt (Nat.find_min' ex ⟨G,_,inferInstance,rfl,bad⟩) small
  exact b (Group.isSolvable_of_comm (order_by_order lt).2.2)

end Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Orders

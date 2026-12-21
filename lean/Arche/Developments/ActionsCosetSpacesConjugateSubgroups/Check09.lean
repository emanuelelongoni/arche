import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Arche.Lessons.Actions.CompareStabilisers

namespace Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check09
open Arche.Lessons.Actions.CompareStabilisers MulAction

open DihedralGroup Subgroup
abbrev D := DihedralGroup 4
def z : D := r 2
def H := zpowers (sr 0 : D)
def K := zpowers z

theorem fixed {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (h : Iso G X Y) (g : G) : Nonempty ({x : X // g • x = x} ≃ {y : Y // g • y = y}) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.subtypeEquiv (fun x => by rw [← he,e.injective.eq_iff])⟩

theorem certificate :
    H.index = 4 ∧ K.index = 4 ∧ Nonempty (H ≃* K) ∧
    (∀ g : D, g * z = z * g) ∧
    (∀ x : D ⧸ H, z • x ≠ x) ∧ (∀ x : D ⧸ K, z • x = x) ∧
    (∀ a, Conj K K a) ∧ (¬ ∃ a, Conj K H a) ∧
    ¬ Iso D (D ⧸ K) (D ⧸ H) ∧
    (∀ {X Y : Type} [MulAction D X] [MulAction D Y], Iso D X Y →
      ∀ g : D, Nonempty ({x : X // g • x = x} ≃ {y : Y // g • y = y})) := by
  have hc : Nat.card H = 2 := by
    rw [H,Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have kc : Nat.card K = 2 := by
    rw [K,Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have central : ∀ g : D, g*z = z*g := by decide
  have inside : z ∈ K := mem_zpowers _
  have outside : z ∉ H := by
    rintro ⟨i,hi⟩
    have := (by decide : ∀ x : D, x = 1 ∨ x = sr 0 → x ≠ z)
    apply this z _ rfl
    change (sr 0 : D) ^ i = z at hi
    rw [← hi, ← zpow_mod_orderOf]
    have ho : orderOf (sr 0 : D) = 2 := orderOf_eq_prime (by decide) (by decide)
    norm_num [ho]
    have cases : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases cases with h|h <;> simp [h]
  have normal : ∀ a, Conj K K a := by
    intro a x
    have commute (b y : D) (hy : y ∈ K) : b⁻¹*y*b = y := by
      obtain ⟨i,rfl⟩ := hy
      rw [mul_assoc, ← ((show Commute b z from central b).zpow_right i).eq, inv_mul_cancel_left]
    constructor
    · intro hx
      rwa [commute a x hx]
    · intro hx
      have he := commute a⁻¹ _ hx
      simp [mul_assoc] at he
      rw [he, ← mul_assoc]
      exact hx
  have nc : ¬ ∃ a, Conj K H a := by
    rintro ⟨a,h⟩
    have := (h z).mp inside
    rw [central a⁻¹, mul_assoc, inv_mul_cancel, mul_one] at this
    exact outside this
  refine ⟨by rw [index_eq_card_div,hc,nat_card], by rw [index_eq_card_div,kc,nat_card],
    ⟨mulEquivOfPrimeCardEq hc kc⟩,central,?_,?_,normal,nc,mt (criterion K H).mp nc,
    fun h => fixed h⟩
  · intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    change (↑(z*x) : D ⧸ H) ≠ ↑x
    rw [ne_comm, ne_eq, QuotientGroup.eq, ← central x, inv_mul_cancel_left]
    exact outside
  · intro q
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    change (↑(z*x) : D ⧸ K) = ↑x
    rw [eq_comm, QuotientGroup.eq, ← central x, inv_mul_cancel_left]
    exact inside
#print axioms certificate

end Arche.Developments.ActionsCosetSpacesConjugateSubgroups.Check09

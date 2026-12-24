import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check07

open QuaternionGroup QuotientGroup

abbrev Q := QuaternionGroup 2
abbrev Z := Subgroup.center Q
abbrev P := QuotientGroup.mk' Z

abbrev C (n : ℕ) := Multiplicative (ZMod n)
def double : C 2 →* C 4 where
  toFun x := if x = 1 then 1 else Multiplicative.ofAdd 2
  map_one' := by simp
  map_mul' := by decide

lemma central (x : Q) : x ∈ Z ↔ x = 1 ∨ x = a 2 := by
  rw [Subgroup.mem_center_iff]
  exact (by decide : ∀ y : Q, (∀ g, g*y = y*g) ↔ y = 1 ∨ y = a 2) x

lemma noCopy (L : Subgroup Q) : IsEmpty ((Q ⧸ Z) ≃* L) := by
  constructor
  intro i
  let f := L.subtype.comp i.toMonoidHom
  have inj : Function.Injective f := Subtype.val_injective.comp i.injective
  have unique (x : Q) (hx : x ∉ Z) : f (x : Q ⧸ Z) = a 2 := by
    have sq : (x : Q ⧸ Z) * x = 1 := by
      apply (QuotientGroup.eq_one_iff (N := Z) (x*x)).mpr
      rw [central]
      exact (by decide : ∀ y : Q, y*y = 1 ∨ y*y = a 2) x
    have u : ∀ y : Q, y*y = 1 → y = 1 ∨ y = a 2 := by decide
    refine (u _ (by rw [← map_mul, sq, map_one])).resolve_left ?_
    intro h
    exact hx ((QuotientGroup.eq_one_iff x).mp (inj (h.trans (map_one f).symm)))
  have eq := inj ((unique (a 1) (by rw [central]; decide)).trans
    (unique (xa 0) (by rw [central]; decide)).symm)
  have bad := QuotientGroup.eq.mp eq
  rw [central] at bad
  exact (by decide : ¬ ((a 1 : Q)⁻¹ * xa 0 = 1 ∨ (a 1 : Q)⁻¹ * xa 0 = a 2)) bad

theorem certificate :
    (∀ {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] (f : G →* H),
      Nonempty ((G ⧸ f.ker) ≃* f.range) ∧ Nat.card f.range * Nat.card f.ker = Nat.card G) ∧
    IsEmpty ((C 2 ⧸ double.ker) ≃* C 4) ∧
    ∀ L : Subgroup Q, IsEmpty ((Q ⧸ P.ker) ≃* L) := by
  refine ⟨fun f => ⟨⟨quotientKerEquivRange f⟩, by
    rw [mul_comm, Subgroup.card_ker_mul_card_range]⟩, ?_, ?_⟩
  · constructor
    intro i
    have k : double.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).mpr (by
      intro x y
      exact (by decide : ∀ x y : C 2, double x = double y → x = y) x y)
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup double.ker
    rw [Nat.card_congr i.toEquiv, k, Subgroup.card_bot, mul_one] at h
    change Nat.card (ZMod 2) = Nat.card (ZMod 4) at h
    simp [Nat.card_eq_fintype_card, ZMod.card] at h
  · intro L
    exact ⟨fun i => (noCopy L).false ((quotientMulEquivOfEq (ker_mk' Z)).symm.trans i)⟩

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check07

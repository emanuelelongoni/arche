import Mathlib
open Ordinal Order
open scoped Ordinal Cardinal
noncomputable section
universe u
namespace Arche.Lessons.OrdinalSets.FalsePower
/-- logic.sets.false-power.witness. Compare ordinal and cardinal exponentiation. -/
theorem witness : (2 : Ordinal.{u}) ^ (ω : Ordinal.{u}) = ω ∧
    ((2 : Ordinal.{u}) ^ (ω : Ordinal.{u})).card < (2 : Ordinal.{u}).card ^ (ω : Ordinal.{u}).card := by
  have powEq : (2 : Ordinal.{u}) ^ (ω : Ordinal.{u}) = ω := by
    rw [← iSup_pow_natCast (by simp : (0 : Ordinal.{u}) < 2)]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro n
      exact_mod_cast (natCast_lt_omega0 (2 ^ n)).le
    · apply omega0_le.mpr
      intro n
      refine le_trans ?_ (Ordinal.le_iSup (fun i : ℕ => (2 : Ordinal.{u}) ^ i) n)
      exact_mod_cast Nat.lt_two_pow_self.le
  refine ⟨powEq, ?_⟩
  rw [powEq, card_omega0, card_ofNat]
  exact Cardinal.cantor _


lemma finitePower (a b : Ordinal) (hb : b < ω) : (a ^ b).card = a.card ^ b.card := by
  obtain ⟨n,rfl⟩ := lt_omega0.mp hb
  clear hb
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, opow_add_one, card_mul, ih, card_add_one, Cardinal.power_add,
      Cardinal.power_one]

lemma support (a b : Ordinal.{u}) (ha : 0 < a) [Zero a.ToType] :
    (a ^ b).card = Cardinal.mk (b.ToType →₀ a.ToType) := by
  rcases lt_or_ge b ω with h|h
  · have fin : Finite b.ToType := Cardinal.mk_lt_aleph0_iff.mp
      (by rw [Cardinal.mk_toType]; exact card_lt_aleph0.mpr h)
    let _ := Fintype.ofFinite b.ToType
    rw [finitePower a b h, ← Cardinal.mk_toType b, Cardinal.mk_finsupp_of_fintype,
        Cardinal.mk_toType a, Cardinal.mk_fintype b.ToType]
    simp
  · have inf : Infinite b.ToType := Cardinal.aleph0_le_mk_iff.mp
      (by rw [Cardinal.mk_toType]; exact aleph0_le_card.mpr h)
    rcases (one_le_iff_pos.mpr ha).eq_or_lt with he|he
    · have sub : Subsingleton a.ToType := Cardinal.le_one_iff_subsingleton.mp
        (by rw [Cardinal.mk_toType, ← he, card_one])
      have uniq := uniqueOfSubsingleton (0 : b.ToType →₀ a.ToType)
      rw [Cardinal.mk_eq_one _]
      simp [← he]
    · have nt : Nontrivial a.ToType := Cardinal.one_lt_iff_nontrivial.mp
        (by rw [Cardinal.mk_toType]; exact one_lt_card.mpr he)
      rw [card_opow_eq_of_omega0_le_right he h, Cardinal.mk_finsupp_of_infinite,
        Cardinal.mk_toType, Cardinal.mk_toType, max_comm]

def supportedCard (a b : Ordinal.{u}) (ha : 0 < a) : Cardinal.{u} :=
  let _ : Zero a.ToType := ⟨Ordinal.ToType.mk ⟨0,ha⟩⟩
  Cardinal.mk (b.ToType →₀ a.ToType)

/-- logic.sets.false-power.witness. The counterexample and both corrected statements. -/
theorem powerComparison :
    ((2 : Ordinal.{u}) ^ (ω : Ordinal.{u}) = ω ∧
      ((2 : Ordinal.{u}) ^ (ω : Ordinal.{u})).card <
        (2 : Ordinal.{u}).card ^ (ω : Ordinal.{u}).card) ∧
    ∀ a b : Ordinal.{u}, ∀ ha : 0 < a,
      (b < ω → (a ^ b).card = a.card ^ b.card) ∧
      (a ^ b).card = supportedCard a b ha := by
  refine ⟨witness, fun a b ha => ⟨finitePower a b, ?_⟩⟩
  let _ : Zero a.ToType := ⟨Ordinal.ToType.mk ⟨0,ha⟩⟩
  exact support a b ha


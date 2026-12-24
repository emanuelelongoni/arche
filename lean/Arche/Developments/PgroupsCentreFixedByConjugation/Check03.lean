import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

namespace Arche.Developments.PgroupsCentreFixedByConjugation.Check03

open MulAction
abbrev C := Multiplicative (ZMod 9)

-- Translate the first summand and leave the extra points alone.
@[instance_reducible] def act (m k : ℕ) (h : m ∣ 9) : MulAction C (ZMod m ⊕ Fin k) where
  smul g := Sum.map (fun x => ZMod.castHom h (ZMod m) g.toAdd + x) id
  one_smul x := by
    cases x with
    | inr => rfl
    | inl a => exact congrArg Sum.inl (show ZMod.castHom h (ZMod m) 0 + a = a by rw [map_zero, zero_add])
  mul_smul g t x := by
    cases x with
    | inr => rfl
    | inl a =>
      let q := ZMod.castHom h (ZMod m)
      exact congrArg Sum.inl (show q (g.toAdd + t.toAdd) + a = q g.toAdd + (q t.toAdd + a) by rw [map_add, add_assoc])

theorem exampleCount (m k : ℕ) [NeZero m] [Nontrivial (ZMod m)] (h : m ∣ 9) :
    letI := act m k h
    Nat.card (ZMod m ⊕ Fin k) = m+k ∧ Nat.card (fixedPoints C (ZMod m ⊕ Fin k)) = k := by
  let _ := act m k h
  refine ⟨by simp [Nat.card_eq_fintype_card, ZMod.card], ?_⟩
  let f : Fin k → fixedPoints C (ZMod m ⊕ Fin k) := fun i => ⟨.inr i, fun _ => rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun i j e => Sum.inr.inj (congrArg Subtype.val e)
    · rintro ⟨x,hx⟩
      cases x with
      | inr i => exact ⟨i,rfl⟩
      | inl a =>
        have e := hx (Multiplicative.ofAdd (1 : ZMod 9))
        change Sum.inl (β := Fin k) (ZMod.castHom h (ZMod m) 1 + a) = .inl a at e
        rw [map_one] at e
        exact (one_ne_zero (α := ZMod m) (add_right_cancel ((Sum.inl.inj e).trans (zero_add a).symm))).elim
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

theorem certificate :
    (∀ (G X : Type*) [Group G] [Finite X] [MulAction G X], Nat.card G = 9 →
      (Nat.card X = 9 ∨ Nat.card X = 12) → (fixedPoints G X).Nonempty →
      3 ≤ Nat.card (fixedPoints G X)) ∧
    IsCyclic C ∧ Nat.card C = 9 ∧
    (letI := act 9 0 (by decide)
     Nat.card (ZMod 9 ⊕ Fin 0) = 9 ∧ Nat.card (fixedPoints C (ZMod 9 ⊕ Fin 0)) = 0) ∧
    (letI := act 9 1 (by decide)
     Nat.card (ZMod 9 ⊕ Fin 1) = 10 ∧ Nat.card (fixedPoints C (ZMod 9 ⊕ Fin 1)) = 1) ∧
    (letI := act 3 2 (by decide)
     Nat.card (ZMod 3 ⊕ Fin 2) = 5 ∧ Nat.card (fixedPoints C (ZMod 3 ⊕ Fin 2)) = 2) := by
  have : Nontrivial (ZMod 9) := ⟨0,1,by decide⟩
  refine ⟨?_, inferInstance, by simp [C, Nat.card_eq_fintype_card, ZMod.card],
    exampleCount 9 0 (by decide), exampleCount 9 1 (by decide), exampleCount 3 2 (by decide)⟩
  intro G X _ _ _ hg hx hf
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Nonempty (fixedPoints G X) := hf.to_subtype
  have pg : IsPGroup 3 G := IsPGroup.of_card (n := 2) hg
  have d : 3 ∣ Nat.card X := by rcases hx with e|e <;> rw [e] <;> decide
  exact Nat.le_of_dvd Nat.card_pos (Nat.modEq_zero_iff_dvd.mp
    ((pg.card_modEq_card_fixedPoints X).symm.trans d.modEq_zero_nat))

#print axioms certificate

end Arche.Developments.PgroupsCentreFixedByConjugation.Check03

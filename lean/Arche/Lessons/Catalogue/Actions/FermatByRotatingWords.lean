import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-! Fermat's congruence, by rotating words of prime length. -/

namespace Arche.Lessons.Catalogue.Actions.FermatByRotatingWords

open MulAction

/-- Words of length `p` in `a` letters, with the places numbered by the residues modulo `p`. -/
def Word (p a : ℕ) := ZMod p → Fin a

/-- Cyclic rotation: the residue `k` moves every letter by `k` places. -/
instance (p a : ℕ) : MulAction (Multiplicative (ZMod p)) (Word p a) where
  smul k w := fun i => w (i + k.toAdd)
  one_smul w := funext fun i => congrArg w (add_zero i)
  mul_smul k l w := funext fun i => congrArg w (by
    change i + (k.toAdd + l.toAdd) = i + k.toAdd + l.toAdd
    rw [add_assoc])

/-- A word is fixed by all rotations exactly when its letters are all equal, so there are `a`. -/
theorem card_fixed (p a : ℕ) :
    Nat.card (fixedPoints (Multiplicative (ZMod p)) (Word p a)) = a := by
  let f : fixedPoints (Multiplicative (ZMod p)) (Word p a) ≃ Fin a :=
    { toFun := fun w => w.1 0
      invFun := fun c => ⟨fun _ => c, fun _ => rfl⟩
      left_inv := fun w => Subtype.ext (funext fun i => by
        have h := congrFun (w.2 (Multiplicative.ofAdd i)) 0
        change w.1 (0 + i) = w.1 0 at h
        rw [zero_add] at h
        exact h.symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f, Nat.card_fin]

/-- The congruence for a nonnegative number, by counting words. -/
theorem natural (p : ℕ) [hp : Fact p.Prime] (a : ℕ) : a ^ p ≡ a [MOD p] := by
  have : Finite (Word p a) := inferInstanceAs (Finite (ZMod p → Fin a))
  have size : Nat.card (Multiplicative (ZMod p)) = p ^ 1 := by
    rw [pow_one]
    exact Nat.card_zmod p
  have h := (IsPGroup.of_card size).card_modEq_card_fixedPoints (Word p a)
  rw [card_fixed] at h
  have words : Nat.card (Word p a) = a ^ p := by
    change Nat.card (ZMod p → Fin a) = a ^ p
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  rwa [words] at h

/-- Atom: `grp.actions.fermat-congruence-by-rotating-words.proof-rotate-length-p-words`.
For a prime `p` and every integer `a`, `a ^ p` is congruent to `a` modulo `p`. -/
theorem fermat (p : ℕ) (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  have := Fact.mk hp
  have pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a pos.ne')
  have same : a ≡ (b : ℤ) [ZMOD p] := by
    rw [← hb]
    exact (Int.mod_modEq a p).symm
  have nat : ((b : ℤ)) ^ p ≡ b [ZMOD p] := by
    have := Int.natCast_modEq_iff.mpr (natural p b)
    rwa [Nat.cast_pow] at this
  exact ((same.pow p).trans nat).trans same.symm

end Arche.Lessons.Catalogue.Actions.FermatByRotatingWords

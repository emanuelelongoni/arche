import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Nat.Even

/-! Claim m5 of "One equation is enough": counting classes for the sign action. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough1.Classes

open Classical

variable {Q : Type*} [Group Q] {n : ℕ}

/-- The identity fixes the coefficients and the other element negates them. -/
noncomputable def act (x : Q) (a : ZMod n) := if x = 1 then a else -a

/-- All tables satisfying the two normalisations and the cocycle equation. -/
def Tables (Q : Type*) [Group Q] (n : ℕ) :=
  {f : Q → Q → ZMod n // (∀ y, f 1 y = 0) ∧ (∀ x, f x 1 = 0) ∧
    ∀ x y z, act x (f y z) + f x (y * z) = f x y + f (x * y) z}

/-- Change of a normalised section by a cochain. -/
def change (f g : Tables Q n) : Prop :=
  ∃ c : Q → ZMod n, c 1 = 0 ∧ ∀ x y, g.val x y =
    f.val x y + c x + act x (c y) - c (x * y)

private theorem classify (hQ : Nat.card Q = 2) (n : ℕ) :
    Nat.card (Quot (@change Q _ n)) = Nat.card {m : ZMod n // -m = m} := by
  obtain ⟨t, ht, uniq⟩ := (Nat.card_eq_two_iff' (1 : Q)).mp hQ
  have casesQ (x : Q) : x = 1 ∨ x = t := or_iff_not_imp_left.mpr (uniq x)
  have tt : t * t = 1 := (casesQ _).resolve_right (fun h => ht (mul_right_cancel (h.trans (one_mul t).symm)))
  let entry : Tables Q n → {m : ZMod n // -m = m} := fun f =>
    ⟨f.val t t, by simpa [tt, act, ht, f.property.1, f.property.2.1] using f.property.2.2 t t t⟩
  have same (f g : Tables Q n) : change f g ↔ entry f = entry g := by
    constructor
    · rintro ⟨c, hc, h⟩
      apply Subtype.ext
      change f.val t t = g.val t t
      simpa [act, ht, tt, hc] using (h t t).symm
    · intro he
      have h : f.val t t = g.val t t := congrArg Subtype.val he
      refine ⟨fun _ => 0, rfl, fun x y => ?_⟩
      rcases casesQ x with rfl | rfl <;> rcases casesQ y with rfl | rfl <;>
        simp [act, h, f.property.1, f.property.2.1, g.property.1, g.property.2.1]
  let eval : Quot (@change Q _ n) → {m : ZMod n // -m = m} :=
    Quot.lift entry (fun f g h => (same f g).mp h)
  apply Nat.card_congr (Equiv.ofBijective eval ?_)
  constructor
  · intro a b
    induction a using Quot.inductionOn with
    | _ f =>
      induction b using Quot.inductionOn with
      | _ g => exact fun h => Quot.sound ((same f g).mpr h)
  · intro m
    let f : Q → Q → ZMod n := fun x y => if x = 1 ∨ y = 1 then 0 else m.val
    have hf : (∀ y, f 1 y = 0) ∧ (∀ x, f x 1 = 0) ∧
        ∀ x y z, act x (f y z) + f x (y * z) = f x y + f (x * y) z := by
      refine ⟨by simp [f], by simp [f], fun x y z => ?_⟩
      rcases casesQ x with rfl | rfl <;> rcases casesQ y with rfl | rfl <;>
        rcases casesQ z with rfl | rfl <;> simp [f, act, tt, ht, m.property]
    refine ⟨Quot.mk _ ⟨f, hf⟩, Subtype.ext ?_⟩
    change f t t = m.val
    simp [f, ht]

/-- Every order-two group, and every positive modulus including one. -/
theorem certificate (Q : Type*) [Group Q] (hQ : Nat.card Q = 2) (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Quot (@change Q _ n)) = if Even n then 2 else 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [classify hQ]
  let zero : {m : ZMod n // -m = m} := ⟨0, neg_zero⟩
  have nonzero (m : {m : ZMod n // -m = m}) (hm : m ≠ zero) :
      m.val.val + m.val.val = n := by
    have : NeZero m.val := ⟨fun h => hm (Subtype.ext h)⟩
    have h := ZMod.val_neg_of_ne_zero m.val
    rw [m.property] at h
    have := m.val.val_lt
    omega
  split
  · rename_i h
    obtain ⟨k, hk⟩ := h
    have hv : (k : ZMod n).val = k := ZMod.val_natCast_of_lt (by omega)
    have : NeZero (k : ZMod n) := ⟨fun h => by rw [h, ZMod.val_zero] at hv; omega⟩
    have hfix : -(k : ZMod n) = k := by
      apply ZMod.val_injective
      rw [ZMod.val_neg_of_ne_zero, hv]
      omega
    apply (Nat.card_eq_two_iff' zero).mpr
    refine ⟨⟨k, hfix⟩, fun h => NeZero.ne (k : ZMod n) (congrArg Subtype.val h), ?_⟩
    intro m hm
    apply Subtype.ext
    apply ZMod.val_injective
    change m.val.val = (k : ZMod n).val
    have := nonzero m hm
    omega
  · rename_i h
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨zero, fun m => ?_⟩
    by_contra hm
    exact h ⟨m.val.val, (nonzero m hm).symm⟩

end Arche.Lessons.Astra.ClaimsDevGrpExtensionsGroupFromCocycleOneEquationIsEnough1.Classes

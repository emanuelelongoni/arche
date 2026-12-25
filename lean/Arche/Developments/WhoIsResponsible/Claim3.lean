import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.WhoIsResponsible.Claim3

/-!
Certificate for the claim `m3` of
`dev.grp.order.algebraic-closure-operator.who-is-responsible`, stated in the section "Congruences are
subalgebras too".

A congruence for the addition of `ℤ/12` is Mathlib's `AddCon (ZMod 12)`, an equivalence relation that
is respected by the addition; it is then respected by the subtraction too. `a.val` is the number of
`0, …, 11` that stands for `a`.
-/

/-- `a` and `b` have the same remainder modulo `d`. -/
def Same (d : ℕ) (a b : ZMod 12) : Prop := a.val % d = b.val % d

instance (d : ℕ) (a b : ZMod 12) : Decidable (Same d a b) := inferInstanceAs (Decidable (_ = _))

/-- For the divisors `2`, `4`, `6` of `12` this is a congruence. -/
def mod (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 6) : AddCon (ZMod 12) where
  r := Same d
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  add' := by
    intro a b c e (h : a.val % d = b.val % d) (k : c.val % d = e.val % d)
    change (a + c).val % d = (b + e).val % d
    rw [ZMod.val_add, ZMod.val_add]
    rcases hd with rfl | rfl | rfl <;> omega

/-- If `0` and `d` are related, so are `a` and `a + k d`. -/
theorem steps (c : AddCon (ZMod 12)) {d : ZMod 12} (h : c 0 d) (a : ZMod 12) (k : ℕ) :
    c a (a + k * d) := by
  induction k with
  | zero => simpa using c.refl a
  | succ k ih =>
    have := c.add ih h
    rwa [add_zero, show a + k * d + d = a + (k + 1 : ℕ) * d by push_cast; ring] at this

/-- The congruence modulo `d` is the smallest one that relates `0` and `d`. -/
theorem mod_le (c : AddCon (ZMod 12)) (d : ℕ) (hd : d = 2 ∨ d = 4 ∨ d = 6) (h : c 0 (d : ZMod 12))
    {a b : ZMod 12} (hab : Same d a b) : c a b := by
  have key : ∃ k : Fin 12, b = a + (k.val : ZMod 12) * (d : ZMod 12) := by
    rcases hd with rfl | rfl | rfl <;> revert a b <;> decide
  obtain ⟨k, rfl⟩ := key
  exact steps c h a k

/-- The claim `m3`. -/
theorem certificate :
    -- the congruences "modulo 4" and "modulo 6" are the smallest with `0 ~ 4`, and with `0 ~ 6`
    ((∀ a b, mod 4 (by decide) a b ↔ a.val % 4 = b.val % 4) ∧
      IsLeast {c : AddCon (ZMod 12) | c 0 4} (mod 4 (by decide)) ∧
      (∀ a b, mod 6 (by decide) a b ↔ a.val % 6 = b.val % 6) ∧
      IsLeast {c : AddCon (ZMod 12) | c 0 6} (mod 6 (by decide))) ∧
    -- the smallest congruence with `0 ~ 4` and `0 ~ 6` is "the same remainder modulo 2"
    (∃ g : AddCon (ZMod 12), IsLeast {c : AddCon (ZMod 12) | c 0 4 ∧ c 0 6} g ∧
      ∀ a b, g a b ↔ a.val % 2 = b.val % 2) ∧
    -- the union of the two congruences relates `0` and `6`, and `6` and `2`, but not `0` and `2`
    ((Same 4 0 6 ∨ Same 6 0 6) ∧ (Same 4 6 2 ∨ Same 6 6 2) ∧ ¬ (Same 4 0 2 ∨ Same 6 0 2)) ∧
    (¬ ∀ a b d, Same 4 a b ∨ Same 6 a b → Same 4 b d ∨ Same 6 b d → Same 4 a d ∨ Same 6 a d) ∧
    -- chains of steps from the two congruences join exactly the elements with the same remainder
    -- modulo 2
    (∀ a b, Relation.ReflTransGen (fun x y => Same 4 x y ∨ Same 6 x y) a b ↔
      a.val % 2 = b.val % 2) ∧
    -- two steps are enough
    ∀ a b : ZMod 12, a.val % 2 = b.val % 2 → ∃ d, Same 6 a d ∧ Same 4 d b := by
  have two : ∀ a b : ZMod 12, a.val % 2 = b.val % 2 → ∃ d, Same 6 a d ∧ Same 4 d b := by decide
  refine ⟨⟨fun _ _ => Iff.rfl, ⟨show Same 4 0 4 by decide, fun c hc _ _ h =>
      mod_le c 4 (by decide) hc h⟩, fun _ _ => Iff.rfl, ⟨show Same 6 0 6 by decide, fun c hc _ _ h =>
      mod_le c 6 (by decide) hc h⟩⟩,
    ⟨mod 2 (by decide), ⟨⟨show Same 2 0 4 by decide, show Same 2 0 6 by decide⟩,
      fun c hc a b h => ?_⟩, fun _ _ => Iff.rfl⟩, by decide, fun h => ?_, fun a b => ⟨?_, ?_⟩, two⟩
  · obtain ⟨d, h1, h2⟩ := two a b h
    exact c.trans (mod_le c 6 (by decide) hc.2 h1) (mod_le c 4 (by decide) hc.1 h2)
  · exact absurd (h 0 6 2 (by decide) (by decide)) (by decide)
  · intro h
    induction h with
    | refl => rfl
    | tail _ s ih =>
      refine ih.trans ?_
      unfold Same at s
      omega
  · intro h
    obtain ⟨d, h1, h2⟩ := two a b h
    exact .tail (.single (.inr h1)) (.inl h2)

end Arche.Developments.WhoIsResponsible.Claim3

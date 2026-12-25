import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false

namespace Arche.Developments.ThereAndBack.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.iso.concrete.there-and-back`, stated in the opening and in
the section "Ask for the way back".

`Div n` is the set of divisors of `n`, ordered by divisibility: `a ≤ b` means that `a` divides `b`. A map
respects divisibility if it is `Monotone`: `a ≤ b` implies `f a ≤ f b`. The definitions and the lemmas on
least and greatest elements are used by the other claims and by the drills.
-/

/-- The divisors of `n`. -/
def Div (n : ℕ) : Type := {d : ℕ // d ∈ n.divisors}

instance (n : ℕ) : Fintype (Div n) := inferInstanceAs (Fintype {d : ℕ // d ∈ n.divisors})
instance (n : ℕ) : DecidableEq (Div n) := inferInstanceAs (DecidableEq {d : ℕ // d ∈ n.divisors})

/-- The order: `a ≤ b` means that the number `a` divides the number `b`. -/
instance (n : ℕ) : PartialOrder (Div n) where
  le a b := a.1 ∣ b.1
  le_refl a := dvd_refl a.1
  le_trans _ _ _ h k := dvd_trans h k
  le_antisymm _ _ h k := Subtype.ext (Nat.dvd_antisymm h k)

instance (n : ℕ) : DecidableLE (Div n) := fun a b => inferInstanceAs (Decidable (a.1 ∣ b.1))

/-- The order of `Div n` is divisibility. -/
theorem le_iff {n : ℕ} (a b : Div n) : a ≤ b ↔ a.1 ∣ b.1 := Iff.rfl

/-- The divisor `d` of `n`. -/
def dv (n d : ℕ) (h : d ∈ n.divisors := by decide) : Div n := ⟨d, h⟩

theorem six (d : Div 6) : d = dv 6 1 ∨ d = dv 6 2 ∨ d = dv 6 3 ∨ d = dv 6 6 := by
  revert d; decide

theorem eight (d : Div 8) : d = dv 8 1 ∨ d = dv 8 2 ∨ d = dv 8 4 ∨ d = dv 8 8 := by
  revert d; decide

section Ends

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {f : P → Q}

/-- A map that respects the order and reaches everything sends a least element to the least one. -/
theorem least (hf : Monotone f) (hs : Function.Surjective f) {x : P} {y : Q} (hx : ∀ a, x ≤ a)
    (hy : ∀ b, y ≤ b) : f x = y := by
  obtain ⟨a, ha⟩ := hs y
  exact le_antisymm (ha ▸ hf (hx a)) (hy _)

/-- And a greatest element to the greatest one. -/
theorem greatest (hf : Monotone f) (hs : Function.Surjective f) {x : P} {y : Q} (hx : ∀ a, a ≤ x)
    (hy : ∀ b, b ≤ y) : f x = y := by
  obtain ⟨a, ha⟩ := hs y
  exact le_antisymm (hy _) (ha ▸ hf (hx a))

end Ends

/-- The map from the divisors of `6` with the values `p, q, r, s` at `1, 2, 3, 6`. -/
def onSix {T : Type*} (p q r s : T) (d : Div 6) : T :=
  if d.1 = 1 then p else if d.1 = 2 then q else if d.1 = 3 then r else s

/-- The map from the divisors of `8` with the values `p, q, r, s` at `1, 2, 4, 8`. -/
def onEight {T : Type*} (p q r s : T) (d : Div 8) : T :=
  if d.1 = 1 then p else if d.1 = 2 then q else if d.1 = 4 then r else s

/-- A map from the divisors of `6` is known from its four values. -/
theorem eq_onSix {T : Type*} (f : Div 6 → T) :
    f = onSix (f (dv 6 1)) (f (dv 6 2)) (f (dv 6 3)) (f (dv 6 6)) := by
  funext d
  rcases six d with rfl | rfl | rfl | rfl <;> rfl

/-- If the ends are fixed, a bijection from the divisors of `6` to a set with four elements can only
exchange the two in the middle. -/
theorem two_ways {T : Type*} {p q r s : T} (all : ∀ t, t = p ∨ t = q ∨ t = r ∨ t = s)
    {f : Div 6 → T} (hf : Function.Injective f) (h1 : f (dv 6 1) = p) (h6 : f (dv 6 6) = s) :
    f = onSix p q r s ∨ f = onSix p r q s := by
  have ne : ∀ {a b : Div 6}, a ≠ b → f a ≠ f b := fun h k => h (hf k)
  have h12 := ne (show dv 6 2 ≠ dv 6 1 by decide)
  have h13 := ne (show dv 6 3 ≠ dv 6 1 by decide)
  have h62 := ne (show dv 6 2 ≠ dv 6 6 by decide)
  have h63 := ne (show dv 6 3 ≠ dv 6 6 by decide)
  have h23 := ne (show dv 6 2 ≠ dv 6 3 by decide)
  rw [h1] at h12 h13
  rw [h6] at h62 h63
  rw [eq_onSix f, h1, h6]
  rcases all (f (dv 6 2)) with a | a | a | a <;> rcases all (f (dv 6 3)) with b | b | b | b <;>
    first
      | exact absurd a h12
      | exact absurd a h62
      | exact absurd b h13
      | exact absurd b h63
      | exact absurd (a.trans b.symm) h23
      | (rw [a, b]; first | exact Or.inl rfl | exact Or.inr rfl)

/-- The map of the opening: `1 ↦ 1`, `2 ↦ 2`, `3 ↦ 4`, `6 ↦ 8`. -/
def toEight : Div 6 → Div 8 := onSix (dv 8 1) (dv 8 2) (dv 8 4) (dv 8 8)

/-- The way back: `1 ↦ 1`, `2 ↦ 2`, `4 ↦ 3`, `8 ↦ 6`. -/
def fromEight : Div 8 → Div 6 := onEight (dv 6 1) (dv 6 2) (dv 6 3) (dv 6 6)

theorem back : Function.LeftInverse fromEight toEight ∧ Function.RightInverse fromEight toEight := by
  constructor <;> (intro x; revert x; decide)

theorem toEight_bijective : Function.Bijective toEight := ⟨back.1.injective, back.2.surjective⟩

theorem toEight_monotone : Monotone toEight := by
  intro a b; revert a b; decide

/-- No inverse map of `toEight` respects divisibility. -/
theorem no_way_back (g : Div 8 → Div 6) (hg : Function.LeftInverse g toEight) : ¬ Monotone g := by
  intro h
  have h2 : g (dv 8 2) = dv 6 2 := hg (dv 6 2)
  have h4 : g (dv 8 4) = dv 6 3 := hg (dv 6 3)
  have := h (show dv 8 2 ≤ dv 8 4 by decide)
  rw [h2, h4] at this
  exact absurd this (by decide)

/-- The subsets of `{2, 3}`, ordered by inclusion. -/
abbrev Sub : Type := {s : Finset ℕ // s ∈ ({2, 3} : Finset ℕ).powerset}

/-- The subset `s` of `{2, 3}`. -/
def sb (s : Finset ℕ) (h : s ∈ ({2, 3} : Finset ℕ).powerset := by decide) : Sub := ⟨s, h⟩

/-- The map `1 ↦ {}`, `2 ↦ {2}`, `3 ↦ {3}`, `6 ↦ {2, 3}`. -/
def toSubsets : Div 6 → Sub := onSix (sb ∅) (sb {2}) (sb {3}) (sb {2, 3})

/-- The other one: `1 ↦ {}`, `2 ↦ {3}`, `3 ↦ {2}`, `6 ↦ {2, 3}`. -/
def toSubsets' : Div 6 → Sub := onSix (sb ∅) (sb {3}) (sb {2}) (sb {2, 3})

theorem sub_all (t : Sub) : t = sb ∅ ∨ t = sb {2} ∨ t = sb {3} ∨ t = sb {2, 3} := by
  revert t; decide

/-- Isomorphisms of ordered sets: bijections with `a ≤ b` if and only if `f a ≤ f b`. -/
def IsOrderIso {P Q : Type*} [LE P] [LE Q] (f : P → Q) : Prop :=
  Function.Bijective f ∧ ∀ a b, a ≤ b ↔ f a ≤ f b

theorem toSubsets_iso : IsOrderIso toSubsets := ⟨by decide, by decide⟩
theorem toSubsets'_iso : IsOrderIso toSubsets' := ⟨by decide, by decide⟩

/-- The two maps are the only isomorphisms of ordered sets. -/
theorem isos : {f : Div 6 → Sub | IsOrderIso f} = {toSubsets, toSubsets'} := by
  ext f
  constructor
  · rintro ⟨hf, h⟩
    have mono : Monotone f := fun a b => (h a b).1
    exact two_ways sub_all hf.1 (least mono hf.2 (by decide) (by decide))
      (greatest mono hf.2 (by decide) (by decide))
  · rintro (rfl | rfl)
    · exact toSubsets_iso
    · exact toSubsets'_iso

/-- The claim `m1`. -/
theorem certificate :
    -- the map of the opening, a bijection that respects divisibility
    (toEight (dv 6 1) = dv 8 1 ∧ toEight (dv 6 2) = dv 8 2 ∧ toEight (dv 6 3) = dv 8 4 ∧
      toEight (dv 6 6) = dv 8 8) ∧
    Function.Bijective toEight ∧ (∀ a b : Div 6, a.1 ∣ b.1 → (toEight a).1 ∣ (toEight b).1) ∧
    -- its inverse does not: it sends 2 to 2 and 4 to 3
    (∀ g : Div 8 → Div 6, Function.LeftInverse g toEight → Function.RightInverse g toEight →
      g (dv 8 2) = dv 6 2 ∧ g (dv 8 4) = dv 6 3 ∧
      ¬ ∀ a b : Div 8, a.1 ∣ b.1 → (g a).1 ∣ (g b).1) ∧
    (2 ∣ 4 ∧ ¬ 2 ∣ 3) ∧
    -- two divisors of 8 can always be compared, 2 and 3 cannot
    (∀ a b : Div 8, a.1 ∣ b.1 ∨ b.1 ∣ a.1) ∧
    (2 ∈ Nat.divisors 6 ∧ 3 ∈ Nat.divisors 6 ∧ ¬ 2 ∣ 3 ∧ ¬ 3 ∣ 2) ∧
    -- the pairs (a, b) with a dividing b
    ((Finset.univ.filter fun p : Div 6 × Div 6 => p.1.1 ∣ p.2.1).card = 9 ∧
      (Finset.univ.filter fun p : Div 8 × Div 8 => p.1.1 ∣ p.2.1).card = 10) ∧
    -- the map to the subsets of {2, 3}
    ((toSubsets (dv 6 1)).1 = ∅ ∧ (toSubsets (dv 6 2)).1 = {2} ∧ (toSubsets (dv 6 3)).1 = {3} ∧
      (toSubsets (dv 6 6)).1 = {2, 3}) ∧
    Function.Bijective toSubsets ∧
    (∀ a b : Div 6, a.1 ∣ b.1 ↔ (toSubsets a).1 ⊆ (toSubsets b).1) ∧
    -- greatest common divisors and least common multiples
    (∀ a b : Div 6, ∃ c : Div 6, c.1 = Nat.gcd a.1 b.1 ∧
      (toSubsets c).1 = (toSubsets a).1 ∩ (toSubsets b).1) ∧
    (∀ a b : Div 6, ∃ c : Div 6, c.1 = Nat.lcm a.1 b.1 ∧
      (toSubsets c).1 = (toSubsets a).1 ∪ (toSubsets b).1) ∧
    -- there are exactly two such maps
    {f : Div 6 → Sub | Function.Bijective f ∧ ∀ a b : Div 6, a.1 ∣ b.1 ↔ (f a).1 ⊆ (f b).1}.ncard
      = 2 := by
  refine ⟨by decide, toEight_bijective, fun a b => @toEight_monotone a b,
    fun g hg _ => ⟨hg (dv 6 2), hg (dv 6 3), fun h => no_way_back g hg fun a b => h a b⟩,
    by decide, by decide, by decide, by decide, by decide, toSubsets_iso.1, toSubsets_iso.2,
    by decide, by decide, ?_⟩
  exact (congrArg Set.ncard isos).trans (Set.ncard_pair (by decide))

end Arche.Developments.ThereAndBack.Claim1

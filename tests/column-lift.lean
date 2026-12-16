import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.ColumnLift

example : (∀ x, h (h x) = 0 ∧ v (v x) = 0 ∧ h (v x) + v (h x) = 0 ∧
    total (total x) = 0) ∧
    (∀ a b, D (a,b) = (4 * (a.val : Needle) - 2 * (b.val : Needle), b)) ∧
    (∀ p x, input p x → output p (D x)) ∧
    (∀ b, D (0,b) = (up b, b)) :=
  wire

#print axioms Arche.ColumnLift.wire

example :
    (∀ b, up b = 0 ↔ b = 0) ∧
    (∃ e : (Needle ⧸ up.range) ≃+ Bit, ∀ c : Needle, e c = (c.val : Bit)) ∧
    (∀ x, d₁ x = 0) ∧
    (∀ a w, Lift a w ↔ w = d₂ a) ∧
    d₂ 1 = 2 ∧ d₂ 1 ≠ 0 ∧ Function.Injective d₂ ∧
    (∃ e : (Dial ⧸ d₂.range) ≃+ Bit, ∀ d : Dial, e d = (d.val : Bit)) ∧
    (∀ p r : ℕ, 3 ≤ r → 2 < p + r) ∧ Candidates :=
  pages

#print axioms Arche.ColumnLift.pages

example : (∀ x, D x = 0 ↔ x = 0) ∧
    (∃ e : (T2 ⧸ D.range) ≃+ Dial, ∀ c d, e ((c,d) : T2) = (c.val : Dial) + 2 * d) :=
  cohomology

#print axioms Arche.ColumnLift.cohomology

example :
    (∀ y, Filtered 1 y) ∧ (∀ y, Filtered 2 y ↔ lowBit y = 0) ∧
    (∀ y, Filtered 3 y ↔ y = 0) ∧
    (∀ d, label (0,d) = d₂ (lowBit d)) ∧
    (∀ c d, lowBit (label (c,d)) = topBit c) ∧
    (∃ e : (Dial ⧸ lowBit.ker) ≃+ Bit, ∀ d : Dial, e d = lowBit d) ∧
    (∀ y, (∃ x, d₂ x = y) ↔ lowBit y = 0) ∧ Function.Injective d₂ :=
  compareLayers

#print axioms Arche.ColumnLift.compareLayers

example :
    (∀ x, Arche.Carry.inclusion Arche.Carry.dial x = d₂ x) ∧
    (∀ y, Arche.Carry.lamp Arche.Carry.dial y = lowBit y) ∧
    (∀ x, Arche.Carry.inclusion Arche.Carry.pair x = (x,0)) ∧
    (∀ z, Arche.Carry.lamp Arche.Carry.pair z = z.2) ∧
    (∃ e : (Dial ⧸ lowBit.ker) ≃+ Bit, ∀ d : Dial, e d = lowBit d) ∧
    (∃ e : (Arche.Carry.Lamps ⧸ visible.ker) ≃+ Bit, ∀ z : Arche.Carry.Lamps, e z = z.2) ∧
    (∀ x y, d₂ x = d₂ y → x = y) ∧
    (∀ y, lowBit y = 0 ↔ ∃ x, d₂ x = y) ∧
    (∀ x y : Bit, ((x,0) : Arche.Carry.Lamps) = (y,0) → x = y) ∧
    (∀ z, visible z = 0 ↔ ∃ x, ((x,0) : Arche.Carry.Lamps) = z) ∧
    IsEmpty (Dial ≃+ Arche.Carry.Lamps) := ambiguity

example : Wiring ∧ Pages ∧ Cohomology ∧ Comparison ∧
    (∀ b, (D (1,b)).1 = 0 ↔ b = 2) ∧ (∀ b, D (1,b) ≠ 0) := pulse

example : Ambiguity ∧ Comparison ∧ label (1,0) = 1 ∧
    label (1,0) + label (1,0) = label (0,1) ∧ label (0,1) ≠ 0 := lamps

#print axioms Arche.ColumnLift.ambiguity
#print axioms Arche.ColumnLift.pulse
#print axioms Arche.ColumnLift.lamps

-- Check independence before reading out a page, and exhaust possible arrows.
example : (∀ a b, topBit (D (a,b)).1 = d₁ a) ∧
    (∀ a b, (QuotientAddGroup.mk (D (a,b)) : T2 ⧸ firstBound.range) =
      QuotientAddGroup.mk (D (a,0))) ∧
    (∀ p q i j r : ℤ, Live p q → Live i j → 1 ≤ r → i = p + r → j = q + 1 - r →
      p = 0 ∧ q = 1 ∧ ((r = 1 ∧ i = 1 ∧ j = 1) ∨ (r = 2 ∧ i = 2 ∧ j = 0))) :=
  candidates

#print axioms Arche.ColumnLift.candidates

-- The printed bound rules out outgoing arrows. It misses the incoming one.
example : (∀ i j r : ℤ, j + 1 < r → (i + r, j + 1 - r).2 < 0) ∧
    ((0 : ℤ) + 2, (1 : ℤ) + 1 - 2) = (2,0) ∧ (2 : ℤ) > 0 + 1 ∧
    d₂ 1 ≠ 0 ∧
    (∀ n : ℕ, (3 + n : ℕ) > 2 ∧
      ∃ e : (Dial ⧸ later n) ≃+ Bit, ∀ d : Dial, e d = lowBit d) ∧
    IsEmpty (Dial ≃+ (Dial ⧸ d₂.range)) := early

example : Wiring ∧ Pages ∧ Failure := deadline

#print axioms Arche.ColumnLift.early
#print axioms Arche.ColumnLift.deadline

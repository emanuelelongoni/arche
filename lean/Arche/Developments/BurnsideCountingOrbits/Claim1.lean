import Arche.Lessons.Actions.OrbitCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Arche.Developments.BurnsideCountingOrbits.Claim1
open MulAction Arche.OrbitCounting

/-!
Certificate for the claim `m1` of `dev.grp.actions.burnside.counting-orbits`, stated in the section
"When may one divide at once?".

A finite group `G` acts on a finite set `X`, which may be empty, with
`N = Nat.card (orbitRel.Quotient G X)` orbits.

1. If no element except `1` leaves a point alone, then `N = |X| / |G|`.
2. If some element other than `1` leaves a point alone, then `N > |X| / |G|`.
3. If every stabiliser has `s` elements, then `N = |X| * s / |G|`, and every orbit has `|G| / s`
   points.

The quotients are taken in `ℚ`. As in the text, 1 and 2 look at the terms of the sum in the average
formula `N = (1 / |G|) ∑_g |Fix g|` (`Arche.OrbitCounting.countFirst`), and 3 counts the marks of
the grid by columns.
-/

universe u v

variable (G : Type u) (X : Type v) [Group G] [MulAction G X]

/-- The average formula without the denominator: `N * |G|` is the sum of the numbers `|Fix g|`. -/
theorem orbits_mul_card [Fintype G] [Fintype X] :
    Nat.card (orbitRel.Quotient G X) * Nat.card G = ∑ g : G, Nat.card (fixedBy X g) := by
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h : (Nat.card (orbitRel.Quotient G X) : ℚ) * Nat.card G =
      ∑ g : G, (Nat.card (fixedBy X g) : ℚ) := by
    rw [countFirst G X]
    field_simp
  exact_mod_cast h

/-- The element `1` leaves every point alone, so one term of the sum is `|X|`. -/
theorem term_one : Nat.card (fixedBy X (1 : G)) = Nat.card X := by
  rw [fixedBy_one_eq_univ, Nat.card_univ]

/-- If no other element leaves a point alone, all other terms are `0`. -/
theorem no_other_fixes [Finite G] [Finite X] (h : ∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x) :
    Nat.card (orbitRel.Quotient G X) * Nat.card G = Nat.card X := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  have zero (g : G) (hg : g ≠ 1) : Nat.card (fixedBy X g) = 0 := by
    have : IsEmpty (fixedBy X g) := ⟨fun x => h g hg x x.property⟩
    exact Nat.card_of_isEmpty
  rw [orbits_mul_card, Fintype.sum_eq_single 1 zero, term_one]

/-- If some other element leaves a point alone, the sum is larger than its term `|X|`. -/
theorem other_fixes [Finite G] [Finite X] (h : ∃ g : G, g ≠ 1 ∧ ∃ x : X, g • x = x) :
    Nat.card X < Nat.card (orbitRel.Quotient G X) * Nat.card G := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  obtain ⟨g, hg, x, hx⟩ := h
  have pos : 0 < Nat.card (fixedBy X g) := by
    have : Nonempty (fixedBy X g) := ⟨⟨x, hx⟩⟩
    exact Nat.card_pos
  rw [orbits_mul_card, ← term_one G X]
  exact Finset.single_lt_sum (f := fun g : G => Nat.card (fixedBy X g)) hg
    (Finset.mem_univ 1) (Finset.mem_univ g) pos
    fun _ _ _ => Nat.zero_le _

/-- With `N` orbits there are `N * |G|` marks in the grid. -/
theorem marks [Fintype G] [Fintype X] :
    Nat.card (Pairs G X) = Nat.card (orbitRel.Quotient G X) * Nat.card G := by
  have h := (fixingPairs G X).2.2
  rw [totalWeight G X, mul_comm] at h
  exact_mod_cast h

/-- If every column of the grid has `s` marks, there are `|X| * s` marks. -/
theorem equal_columns [Finite G] [Finite X] (s : ℕ)
    (h : ∀ x : X, Nat.card (stabilizer G x) = s) :
    Nat.card (orbitRel.Quotient G X) * Nat.card G = Nat.card X * s := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  rw [← marks, columns G X, Finset.sum_congr rfl fun x _ => h x, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-- If every stabiliser has `s` elements, every orbit has `|G| / s` points. -/
theorem equal_orbits [Finite G] [Finite X] (s : ℕ)
    (h : ∀ x : X, Nat.card (stabilizer G x) = s) (x : X) :
    (Nat.card (orbit G x) : ℚ) = Nat.card G / s := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← h x, columnSize G X x, div_div_cancel₀ hG]

/-- The claim `m1`. -/
theorem certificate [Finite G] [Finite X] :
    ((∀ g : G, g ≠ 1 → ∀ x : X, g • x ≠ x) →
      (Nat.card (orbitRel.Quotient G X) : ℚ) = Nat.card X / Nat.card G) ∧
    ((∃ g : G, g ≠ 1 ∧ ∃ x : X, g • x = x) →
      (Nat.card (orbitRel.Quotient G X) : ℚ) > Nat.card X / Nat.card G) ∧
    (∀ s : ℕ, (∀ x : X, Nat.card (stabilizer G x) = s) →
      (Nat.card (orbitRel.Quotient G X) : ℚ) = Nat.card X * s / Nat.card G ∧
      ∀ x : X, (Nat.card (orbit G x) : ℚ) = Nat.card G / s) := by
  have hG : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  refine ⟨fun h => ?_, fun h => ?_, fun s h => ⟨?_, equal_orbits G X s h⟩⟩
  · rw [eq_div_iff hG.ne']
    exact_mod_cast no_other_fixes G X h
  · rw [gt_iff_lt, div_lt_iff₀ hG]
    exact_mod_cast other_fixes G X h
  · rw [eq_div_iff hG.ne']
    exact_mod_cast equal_columns G X s h

end Arche.Developments.BurnsideCountingOrbits.Claim1

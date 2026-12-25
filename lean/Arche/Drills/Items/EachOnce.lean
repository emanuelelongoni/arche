import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.foundations.cayley-table-latin.each-once`. The identity
`e` is `1` in a group that is written with multiplication. -/

set_option autoImplicit false

namespace Arche.Drills.Items.EachOnce

/-! ### Two factors to remove -/

/-- Drill `dev.grp.foundations.cayley-table-latin.each-once/unknown-in-the-middle`. In every group
`axb = c` has the solution `x = a⁻¹cb⁻¹` and no other, by the two steps of the explanation. For the
permutations `a = (1 2)`, `b = (1 2 3)` and `c = (1 3)` none of the other three options is a solution. -/
theorem unknown_in_the_middle :
    (∀ (G : Type*) [Group G] (a b c : G),
      (∀ x : G, a * x * b = c ↔ x = a⁻¹ * c * b⁻¹) ∧ a * (a⁻¹ * c * b⁻¹) * b = c ∧
      (∀ x : G, a * x * b = c ↔ x * b = a⁻¹ * c) ∧ (∀ x : G, x * b = a⁻¹ * c ↔ x = a⁻¹ * c * b⁻¹)) ∧
    (∃ a b c : Equiv.Perm (Fin 3), a = Equiv.swap 0 1 ∧ b = c[0, 1, 2] ∧ c = Equiv.swap 0 2 ∧
      a * (a⁻¹ * b⁻¹ * c) * b ≠ c ∧ a * (c * a⁻¹ * b⁻¹) * b ≠ c ∧ a * (b⁻¹ * c * a⁻¹) * b ≠ c) := by
  refine ⟨fun G _ a b c => ?_, _, _, _, rfl, rfl, rfl, by decide, by decide, by decide⟩
  have h1 : ∀ x : G, a * x * b = c ↔ x * b = a⁻¹ * c := fun x => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  have h2 : ∀ x : G, x * b = a⁻¹ * c ↔ x = a⁻¹ * c * b⁻¹ := fun x => eq_mul_inv_iff_mul_eq.symm
  exact ⟨fun x => (h1 x).trans (h2 x), by group, h1, h2⟩

/-! ### Maps made from the product -/

/-- Drill `dev.grp.foundations.cayley-table-latin.each-once/nothing-lost`. In every group and for every `a`
the maps `x ↦ axa`, `x ↦ ax⁻¹` and `x ↦ x⁻¹` are bijections, and they are undone by `x ↦ a⁻¹xa⁻¹`,
`y ↦ y⁻¹a` and `x ↦ x⁻¹`. The map `x ↦ xx` is no bijection in a group with an `x ≠ e` for which `xx = e`, and
every group with exactly two elements has such an `x`; there all squares are `e`. The map `x ↦ xax⁻¹` sends
everything to `e` if `a = e`, so it is no bijection then if the group has more than one element. There are
groups with exactly two elements, and in them both refutations apply. -/
theorem nothing_lost :
    (∀ (G : Type*) [Group G] (a : G),
      Function.Bijective (fun x : G => a * x * a) ∧ Function.Bijective (fun x : G => a * x⁻¹) ∧
      Function.Bijective (fun x : G => x⁻¹) ∧
      (∀ x : G, a⁻¹ * (a * x * a) * a⁻¹ = x ∧ a * (a⁻¹ * x * a⁻¹) * a = x) ∧
      (∀ x y : G, y = a * x⁻¹ ↔ x = y⁻¹ * a) ∧ ∀ x : G, x⁻¹⁻¹ = x) ∧
    (∀ (G : Type*) [Group G] (x : G), x ≠ 1 → x * x = 1 →
      x * x = 1 * 1 ∧ ¬ Function.Bijective (fun x : G => x * x)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 2 → (∃ x : G, x ≠ 1 ∧ x * x = 1) ∧ ∀ x : G, x * x = 1) ∧
    (∀ (G : Type*) [Group G], (∀ x : G, x * 1 * x⁻¹ = 1) ∧
      (Nontrivial G → ¬ Function.Bijective (fun x : G => x * 1 * x⁻¹))) ∧
    Nat.card (Multiplicative (ZMod 2)) = 2 := by
  refine ⟨fun G _ a => ⟨?_, ?_, (Equiv.inv G).bijective, fun x => ⟨by group, by group⟩, fun x y => ?_,
    inv_inv⟩, fun G _ x hx h => ⟨by rw [h, one_mul], fun hb => hx (hb.1 (by simpa using h))⟩,
    fun G _ h => ?_, fun G _ => ⟨fun x => by group, ?_⟩, by simp [Nat.card_eq_fintype_card]⟩
  · exact Function.bijective_iff_has_inverse.2
      ⟨fun x => a⁻¹ * x * a⁻¹, fun x => by group, fun x => by group⟩
  · exact Function.bijective_iff_has_inverse.2
      ⟨fun y => y⁻¹ * a, fun x => by group, fun x => by group⟩
  · constructor
    · rintro rfl; group
    · rintro rfl; group
  · have sq : ∀ x : G, x * x = 1 := fun x => by rw [← pow_two, ← h, pow_card_eq_one']
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    exact ⟨⟨x, hx, sq x⟩, sq⟩
  · rintro ⟨x, y, hxy⟩ hb
    exact hxy (hb.1 (by simp))

/-! ### Complete a table -/

/-- Drill `dev.grp.foundations.cayley-table-latin.each-once/five-elements-from-two-products`. In every group
whose elements are exactly the five different elements `1, a, b, c, d`, and in which `aa = b` and `ab = c`,
the product `bb` is `d` and none of the other options. On the way `ad = 1`, `ac = d` and
`bb = (aa)b = a(ab) = ac`; and `bb = c` would say `bb = ab`, so `b = a`. There is such a group: the residues
modulo `5` under addition with `a, b, c, d = 1, 2, 3, 4`. -/
theorem five_elements_from_two_products :
    (∀ (G : Type*) [Group G] (a b c d : G), [1, a, b, c, d].Nodup →
      (∀ x : G, x = 1 ∨ x = a ∨ x = b ∨ x = c ∨ x = d) → a * a = b → a * b = c →
      (b * b = d ∧ b * b ≠ 1 ∧ b * b ≠ a ∧ b * b ≠ c) ∧
      a * d = 1 ∧ a * c = d ∧ b * b = (a * a) * b ∧ (a * a) * b = a * (a * b) ∧ a * (a * b) = a * c ∧
      (b * b = a * b → b = a)) ∧
    (∃ a b c d : Multiplicative (ZMod 5), [1, a, b, c, d].Nodup ∧
      (∀ x, x = 1 ∨ x = a ∨ x = b ∨ x = c ∨ x = d) ∧ a * a = b ∧ a * b = c) := by
  refine ⟨fun G _ a b c d hd hall hab hac => ?_, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2,
    Multiplicative.ofAdd 3, Multiplicative.ofAdd 4, by decide, by decide, by decide, by decide⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨h1a, h1b, h1c, h1d⟩, ⟨hanb, hanc, hand⟩, ⟨hbnc, hbnd⟩, hcnd, -⟩ := hd
  have had : a * d = 1 := by
    rcases hall (a * d) with h | h | h | h | h
    · exact h
    · exact absurd (mul_eq_left.1 h).symm h1d
    · exact absurd (mul_left_cancel (h.trans hab.symm)).symm hand
    · exact absurd (mul_left_cancel (h.trans hac.symm)).symm hbnd
    · exact absurd (mul_eq_right.1 h).symm h1a
  have hacd : a * c = d := by
    rcases hall (a * c) with h | h | h | h | h
    · exact absurd (mul_left_cancel (h.trans had.symm)) hcnd
    · exact absurd (mul_eq_left.1 h).symm h1c
    · exact absurd (mul_left_cancel (h.trans hab.symm)).symm hanc
    · exact absurd (mul_left_cancel (h.trans hac.symm)).symm hbnc
    · exact h
  have e : b * b = a * c := by
    calc b * b = (a * a) * b := by rw [hab]
      _ = a * (a * b) := mul_assoc a a b
      _ = a * c := by rw [hac]
  have hbb : b * b = d := e.trans hacd
  exact ⟨⟨hbb, hbb ▸ Ne.symm h1d, hbb ▸ Ne.symm hand, hbb ▸ Ne.symm hcnd⟩, had, hacd, by rw [hab],
    mul_assoc a a b, by rw [hac], mul_right_cancel⟩

/-! ### The same up to names? -/

/-- Drill `dev.grp.foundations.cayley-table-latin.each-once/own-inverses-counted`. Among the residues
modulo `6` and modulo `5` under addition `2` and `1` elements have `x + x = 0`: they are `0, 3` and `0`. Of
the residues `1, 5, 7, 11` modulo `12` all four have the square `1`, and of `1, 3, 7, 9` modulo `10` the two
residues `1` and `9`. Each of the last two sets consists of all residues with an inverse for multiplication,
so it is a group. The squares are those of the explanation. -/
theorem own_inverses_counted :
    ((Finset.univ.filter fun x : ZMod 6 => x + x = 0).card = 2 ∧
      (Finset.univ.filter fun x : ZMod 5 => x + x = 0).card = 1 ∧
      (({1, 5, 7, 11} : Finset (ZMod 12)).filter fun x => x * x = 1).card = 4 ∧
      (({1, 3, 7, 9} : Finset (ZMod 10)).filter fun x => x * x = 1).card = 2) ∧
    ((Finset.univ.filter fun x : ZMod 6 => x + x = 0) = {0, 3} ∧
      (Finset.univ.filter fun x : ZMod 5 => x + x = 0) = {0} ∧
      (({1, 3, 7, 9} : Finset (ZMod 10)).filter fun x => x * x = 1) = {1, 9}) ∧
    ((∀ x : ZMod 12, x ∈ ({1, 5, 7, 11} : Finset (ZMod 12)) ↔ ∃ y, x * y = 1) ∧
      ∀ x : ZMod 10, x ∈ ({1, 3, 7, 9} : Finset (ZMod 10)) ↔ ∃ y, x * y = 1) ∧
    (((5 * 5 = 25 ∧ (25 : ZMod 12) = 1) ∧ (7 * 7 = 49 ∧ (49 : ZMod 12) = 1) ∧
        (11 * 11 = 121 ∧ (121 : ZMod 12) = 1)) ∧
      ((3 : ZMod 10) * 3 = 9 ∧ (7 : ZMod 10) * 7 = 9 ∧ (9 : ZMod 10) * 9 = 1)) := by
  decide

/-- The set `S` with the operation `op` is isomorphic to the residues modulo `4` under addition: a map `f`
sends different residues to different elements, its values are exactly the elements of `S`, and it carries
sums to products. -/
def LikeFour {α : Type*} (S : Set α) (op : α → α → α) : Prop :=
  ∃ f : ZMod 4 → α, Function.Injective f ∧ Set.range f = S ∧ ∀ x y, f (x + y) = op (f x) (f y)

/-- If all elements of `S` have the same square, `S` is not isomorphic to the residues modulo `4`. -/
theorem not_likeFour {α : Type*} {S : Set α} {op : α → α → α} {e : α} (h : ∀ x ∈ S, op x x = e) :
    ¬ LikeFour S op := by
  rintro ⟨f, inj, rfl, hf⟩
  have h1 := hf 1 1
  have h0 := hf 0 0
  rw [h _ ⟨_, rfl⟩] at h1 h0
  exact absurd (inj (h1.trans h0.symm)) (by decide)

/-- Drill `dev.grp.foundations.cayley-table-latin.each-once/like-the-clock-with-four`. The residues
`1, 3, 7, 9` modulo `10` under multiplication and `0, 2, 4, 6` modulo `8` under addition are isomorphic to
the residues modulo `4` under addition, by `0, 1, 2, 3 ↦ 1, 3, 9, 7` and by doubling. The residues
`1, 5, 7, 11` modulo `12` and the pairs of residues modulo `2` are not: there each element is its own
inverse, and `1 + 1` is not `0` modulo `4`. -/
theorem like_the_clock_with_four :
    (LikeFour ({1, 3, 7, 9} : Set (ZMod 10)) (· * ·) ∧
      ¬ LikeFour ({1, 5, 7, 11} : Set (ZMod 12)) (· * ·) ∧
      LikeFour ({0, 2, 4, 6} : Set (ZMod 8)) (· + ·) ∧
      ¬ LikeFour (Set.univ : Set (ZMod 2 × ZMod 2)) (· + ·)) ∧
    (∃ f : ZMod 4 → ZMod 10, (f 0 = 1 ∧ f 1 = 3 ∧ f 2 = 9 ∧ f 3 = 7) ∧ Function.Injective f ∧
      Set.range f = {1, 3, 7, 9} ∧ ∀ x y, f (x + y) = f x * f y) ∧
    (∃ f : ZMod 4 → ZMod 8, (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 4 ∧ f 3 = 6) ∧ Function.Injective f ∧
      Set.range f = {0, 2, 4, 6} ∧ ∀ x y, f (x + y) = f x + f y) ∧
    ((3 : ZMod 10) ^ 0 = 1 ∧ (3 : ZMod 10) ^ 1 = 3 ∧ (3 : ZMod 10) ^ 2 = 9 ∧ (3 : ZMod 10) ^ 3 = 7 ∧
      (3 : ZMod 10) ^ 4 = 1) ∧
    ((∀ x ∈ ({1, 5, 7, 11} : Set (ZMod 12)), x * x = 1) ∧ (∀ x : ZMod 2 × ZMod 2, x + x = 0) ∧
      (1 : ZMod 4) + 1 ≠ 0) := by
  have s12 : ∀ x ∈ ({1, 5, 7, 11} : Set (ZMod 12)), x * x = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have s2 : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
  have A : ∃ f : ZMod 4 → ZMod 10, (f 0 = 1 ∧ f 1 = 3 ∧ f 2 = 9 ∧ f 3 = 7) ∧ Function.Injective f ∧
      Set.range f = {1, 3, 7, 9} ∧ ∀ x y, f (x + y) = f x * f y := by
    refine ⟨fun x => 3 ^ x.val, by decide, by decide, ?_, by decide⟩
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert y; decide
  have B : ∃ f : ZMod 4 → ZMod 8, (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 4 ∧ f 3 = 6) ∧ Function.Injective f ∧
      Set.range f = {0, 2, 4, 6} ∧ ∀ x y, f (x + y) = f x + f y := by
    refine ⟨fun x => 2 * (x.val : ZMod 8), by decide, by decide, ?_, by decide⟩
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert y; decide
  refine ⟨⟨?_, not_likeFour s12, ?_, not_likeFour fun x _ => s2 x⟩, A, B, by decide, s12, s2, by decide⟩
  · obtain ⟨f, -, h⟩ := A; exact ⟨f, h⟩
  · obtain ⟨f, -, h⟩ := B; exact ⟨f, h⟩

/-! ### Two by two -/

/-- An `a ≠ e` with `aa = e` makes the number of elements even (Lean gives an infinite group the number
`0`). -/
theorem even_card {G : Type*} [Group G] {a : G} (ha : a ≠ 1) (h : a * a = 1) : Even (Nat.card G) := by
  have o : orderOf a = 2 := orderOf_eq_prime (by rw [pow_two, h]) ha
  rw [even_iff_two_dvd, ← o]
  exact orderOf_dvd_natCard a

/-- Drill `dev.grp.foundations.cayley-table-latin.each-once/five-and-an-own-inverse`. No group with exactly
five elements contains an `a ≠ e` with `aa = e`. In every group with such an element, multiplying by `a` from
the left sends `x` to `ax`, `ax` back to `x`, and no `x` to itself; so if the group is finite, the number of
its elements is even, and `5` is odd. There is a group with exactly five elements. -/
theorem five_and_an_own_inverse :
    (¬ ∃ (G : Type*) (_ : Group G) (a : G), Nat.card G = 5 ∧ a ≠ 1 ∧ a * a = 1) ∧
    (∀ (G : Type*) [Group G] (a : G), a ≠ 1 → a * a = 1 →
      (∀ x : G, a * (a * x) = x ∧ a * x ≠ x) ∧ (Finite G → Even (Nat.card G))) ∧
    ¬ Even 5 ∧ Nat.card (Multiplicative (ZMod 5)) = 5 := by
  refine ⟨?_, fun G _ a ha h => ⟨fun x => ⟨by rw [← mul_assoc, h, one_mul], fun hx => ?_⟩,
    fun _ => even_card ha h⟩, by decide, by simp [Nat.card_eq_fintype_card]⟩
  · rintro ⟨G, _, a, h5, ha, h⟩
    exact absurd (h5 ▸ even_card ha h) (by decide)
  · exact ha (mul_eq_right.1 hx)

end Arche.Drills.Items.EachOnce

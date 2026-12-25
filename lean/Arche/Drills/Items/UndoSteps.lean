import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.foundations.units-of-a-monoid.undo`. In a product `fg`
of maps the right factor `g` acts first; `f ∘ g` is read in the same way. The identity `e` is `1`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.UndoSteps

/-! ### One map after the other -/

/-- Drill `dev.grp.foundations.units-of-a-monoid.undo/follow-an-element`. Let `f` send `1, 2, 3` to
`2, 3, 1`, and let `g` send them to `2, 1, 3`, in any set in which three elements have these names. Then
`fg` sends `1, 2, 3` to `3, 2, 1`, by the intermediate steps `2, 1, 3`. In the other order `gf` sends `1` to
`1`, and if `1` and `3` are different this is a different map. There are such bijections of `{1, 2, 3}`. -/
theorem follow_an_element :
    (∀ (X : Type*) (one two three : X) (f g : X → X),
      f one = two → f two = three → f three = one → g one = two → g two = one → g three = three →
      ((f ∘ g) one = three ∧ (f ∘ g) two = two ∧ (f ∘ g) three = one) ∧
      (g ∘ f) one = one ∧ (one ≠ three → f ∘ g ≠ g ∘ f)) ∧
    (∃ f g : Equiv.Perm (Fin 3), f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 0 ∧ g 0 = 1 ∧ g 1 = 0 ∧ g 2 = 2) := by
  refine ⟨fun X one two three f g f1 f2 f3 g1 g2 g3 => ?_, c[0, 1, 2], Equiv.swap 0 1, by decide⟩
  have h : (f ∘ g) one = three := by simp [g1, f2]
  have h' : (g ∘ f) one = one := by simp [f1, g2]
  refine ⟨⟨h, by simp [g2, f1], by simp [g3, f3]⟩, h', fun ne e => ne ?_⟩
  rw [← h, e, h']

/-! ### Can it be undone? -/

/-- The map `f` from `X` to `X` can be undone by a map from `X` to `X`. -/
def CanBeUndone {X : Type*} (f : X → X) : Prop := ∃ g : X → X, (∀ x, g (f x) = x) ∧ ∀ x, f (g x) = x

/-- Drill `dev.grp.foundations.units-of-a-monoid.undo/maps-with-a-way-back`. `x ↦ x + 5` on the integers,
`x ↦ 2x` on the rational numbers and `x ↦ 1 - x` on the integers can be undone; `x ↦ 2x` and `x ↦ |x|` on
the integers cannot. The rest are the reasons given: subtracting `5`, halving, the images of `x ↦ 2x` on
the integers are exactly the even numbers, so `3` is none, exactly `1` and `-1` are sent to `1` by `|x|`,
and `1 - (1 - x) = x`. A map can be undone exactly when it is a bijection. -/
theorem maps_with_a_way_back :
    (CanBeUndone (fun x : ℤ => x + 5) ∧ ¬ CanBeUndone (fun x : ℤ => 2 * x) ∧
      CanBeUndone (fun x : ℚ => 2 * x) ∧ ¬ CanBeUndone (fun x : ℤ => |x|) ∧
      CanBeUndone (fun x : ℤ => 1 - x)) ∧
    ((∀ x : ℤ, x + 5 - 5 = x ∧ x - 5 + 5 = x) ∧ (∀ x : ℚ, 2 * x / 2 = x ∧ 2 * (x / 2) = x) ∧
      (∀ n : ℤ, (∃ x : ℤ, 2 * x = n) ↔ Even n) ∧ (¬ ∃ x : ℤ, 2 * x = 3) ∧
      (∀ x : ℤ, |x| = 1 ↔ x = 1 ∨ x = -1) ∧ ∀ x : ℤ, 1 - (1 - x) = x) ∧
    (∀ (X : Type*) (f : X → X), CanBeUndone f ↔ Function.Bijective f) := by
  have three : ¬ ∃ x : ℤ, 2 * x = 3 := by rintro ⟨x, h⟩; omega
  refine ⟨⟨⟨fun x => x - 5, fun x => by ring, fun x => by ring⟩, ?_,
      ⟨fun x => x / 2, fun x => by ring, fun x => by ring⟩, ?_,
      ⟨fun x => 1 - x, fun x => by ring, fun x => by ring⟩⟩,
    ⟨fun x => ⟨by ring, by ring⟩, fun x => ⟨by ring, by ring⟩, fun n => ?_, three,
      fun x => abs_eq zero_le_one, fun x => by ring⟩, fun X f => ?_⟩
  · rintro ⟨g, -, h⟩
    exact three ⟨g 3, h 3⟩
  · rintro ⟨g, h, -⟩
    have h1 : g 1 = 1 := h 1
    have h2 : g |-1| = -1 := h (-1)
    rw [abs_neg, abs_one] at h2
    omega
  · rw [even_iff_exists_two_mul]
    exact exists_congr fun x => eq_comm
  · exact Function.bijective_iff_has_inverse.symm

/-! ### Go through the laws -/

/-- Drill `dev.grp.foundations.units-of-a-monoid.undo/the-larger-of-two`, on the integers from `1` on,
with the larger of two numbers as the product. The operation stays in the set, brackets may be moved, and
there is an identity, but not every element has an inverse. The rest is the explanation: `x * x = x`, a
bracketed product is the largest of the three numbers, the identity is `1` and nothing else, `2 * y` is at
least `2`, so `2` has no inverse. -/
theorem the_larger_of_two :
    let S : Set ℤ := {n | 1 ≤ n}
    ((∀ x ∈ S, ∀ y ∈ S, max x y ∈ S) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, max (max x y) z = max x (max y z)) ∧
      (∃ e ∈ S, ∀ x ∈ S, max e x = x ∧ max x e = x) ∧
      ¬ ∃ e ∈ S, (∀ x ∈ S, max e x = x ∧ max x e = x) ∧
        ∀ x ∈ S, ∃ y ∈ S, max x y = e ∧ max y x = e) ∧
    (∀ x : ℤ, max x x = x) ∧
    (∀ x y z m : ℤ, max (max x y) z = m ↔ (m = x ∨ m = y ∨ m = z) ∧ x ≤ m ∧ y ≤ m ∧ z ≤ m) ∧
    (∀ e ∈ S, (∀ x ∈ S, max e x = x ∧ max x e = x) ↔ e = 1) ∧
    (∀ y : ℤ, 2 ≤ max 2 y) ∧ ¬ ∃ y ∈ S, max 2 y = 1 := by
  intro S
  have mem : ∀ n : ℤ, n ∈ S ↔ 1 ≤ n := fun n => Iff.rfl
  have idn : ∀ e ∈ S, (∀ x ∈ S, max e x = x ∧ max x e = x) ↔ e = 1 := by
    intro e he
    rw [mem] at he
    constructor
    · intro h
      have := (h 1 (le_refl (1 : ℤ))).1
      omega
    · rintro rfl x hx
      rw [mem] at hx
      omega
  have two : ¬ ∃ y ∈ S, max 2 y = 1 := by rintro ⟨y, -, h⟩; omega
  refine ⟨⟨fun x hx y hy => ?_, fun x _ y _ z _ => max_assoc x y z,
    ⟨1, le_refl (1 : ℤ), (idn 1 (le_refl (1 : ℤ))).2 rfl⟩, ?_⟩, max_self, fun x y z m => by omega, idn,
    fun y => le_max_left 2 y, two⟩
  · rw [mem] at *; omega
  · rintro ⟨e, he, h, hi⟩
    obtain rfl := (idn e he).1 h
    obtain ⟨y, hy, h2, -⟩ := hi 2 (by rw [mem]; norm_num)
    exact two ⟨y, hy, h2⟩

/-- Drill `dev.grp.foundations.units-of-a-monoid.undo/sum-and-one-more`. The integers with
`x * y = x + y + 1` are a group: there is a group structure on them with this product, the identity `-1` and
the inverse `-2 - x` of `x`. The other parts are the computations of the explanation, on both sides. -/
theorem sum_and_one_more :
    (∃ g : Group ℤ, (∀ x y : ℤ, g.mul x y = x + y + 1) ∧ g.one = -1 ∧ ∀ x : ℤ, g.inv x = -2 - x) ∧
    (∀ x y z : ℤ, (x + y + 1) + z + 1 = x + y + z + 2 ∧ x + (y + z + 1) + 1 = x + y + z + 2) ∧
    (∀ x : ℤ, x + (-1) + 1 = x ∧ (-1) + x + 1 = x) ∧
    (∀ x : ℤ, x + (-2 - x) + 1 = -1 ∧ (-2 - x) + x + 1 = -1) := by
  refine ⟨⟨@Group.ofLeftAxioms ℤ ⟨fun x y => x + y + 1⟩ ⟨fun x => -2 - x⟩ ⟨-1⟩ ?_ ?_ ?_,
    fun _ _ => rfl, rfl, fun _ => rfl⟩, fun x y z => ⟨by ring, by ring⟩, fun x => ⟨by ring, by ring⟩,
    fun x => ⟨by ring, by ring⟩⟩
  · intro x y z
    change (x + y + 1) + z + 1 = x + (y + z + 1) + 1
    ring
  · intro x
    change -1 + x + 1 = x
    ring
  · intro x
    change (-2 - x) + x + 1 = -1
    ring

/-! ### Undo three steps -/

/-- Drill `dev.grp.foundations.units-of-a-monoid.undo/undo-there-and-back`. In every group `ab⁻¹a⁻¹` is the
inverse of `aba⁻¹`, on both sides, by the computation of the explanation. For the permutations
`a = (1 2 3)` and `b = (1 2)` none of the other three is the inverse. The option `b⁻¹` is right exactly
when `ab = ba`. -/
theorem undo_there_and_back :
    (∀ (G : Type*) [Group G] (a b : G),
      (a * b * a⁻¹)⁻¹ = a * b⁻¹ * a⁻¹ ∧
      (a * b * a⁻¹) * (a * b⁻¹ * a⁻¹) = 1 ∧ (a * b⁻¹ * a⁻¹) * (a * b * a⁻¹) = 1 ∧
      (a * b * a⁻¹)⁻¹ = a⁻¹⁻¹ * b⁻¹ * a⁻¹ ∧
      ((a * b * a⁻¹)⁻¹ = b⁻¹ ↔ a * b = b * a)) ∧
    (∃ a b : Equiv.Perm (Fin 3), a = c[0, 1, 2] ∧ b = Equiv.swap 0 1 ∧
      (a * b * a⁻¹)⁻¹ ≠ a⁻¹ * b⁻¹ * a ∧ (a * b * a⁻¹)⁻¹ ≠ a⁻¹ * b * a ∧
      (a * b * a⁻¹)⁻¹ ≠ b⁻¹) := by
  refine ⟨fun G _ a b => ⟨by group, by group, by group, by group, ?_⟩, _, _, rfl, rfl, by decide,
    by decide, by decide⟩
  rw [inv_inj, mul_inv_eq_iff_eq_mul]

/-! ### From the product to its factors -/

/-- If the order does not matter and `(ab)c = e`, then `bc` is an inverse of `a`. -/
theorem inverse_of_factor {M : Type*} [CommMonoid M] {a b c : M} (h : (a * b) * c = 1) :
    a * (b * c) = 1 ∧ (b * c) * a = 1 := by
  rw [mul_assoc] at h
  exact ⟨h, by rw [mul_comm, h]⟩

/-- Drill `dev.grp.foundations.units-of-a-monoid.undo/a-factor-of-an-invertible`. The set has an associative
operation with an identity. If the order does not matter and `c` is an inverse of `ab`, then `bc` is an
inverse of `a`, so `a` has an inverse. Without the condition on the order `a(bc) = e` still holds. But then
`a` need not have an inverse, not even one from the left: among the maps of the numbers `0, 1, 2, …` there
are `a` and `b` with `ab` the identity, and no `d` with `da` the identity. -/
theorem a_factor_of_an_invertible :
    (∀ (M : Type*) [CommMonoid M] (a b : M),
      (∃ c, (a * b) * c = 1 ∧ c * (a * b) = 1) → ∃ d, a * d = 1 ∧ d * a = 1) ∧
    (∀ (M : Type*) [CommMonoid M] (a b c : M), (a * b) * c = 1 → a * (b * c) = 1 ∧ (b * c) * a = 1) ∧
    (∀ (M : Type*) [Monoid M] (a b c : M), (a * b) * c = 1 → a * (b * c) = 1) ∧
    (∃ a b : Function.End ℕ, (∃ c, (a * b) * c = 1 ∧ c * (a * b) = 1) ∧ ¬ ∃ d, d * a = 1) := by
  refine ⟨fun M _ a b ⟨c, h, _⟩ => ⟨b * c, inverse_of_factor h⟩,
    fun M _ a b c h => inverse_of_factor h, fun M _ a b c h => by rw [← mul_assoc, h],
    fun n => n - 1, fun n => n + 1, ⟨1, ?_, ?_⟩, ?_⟩
  · rfl
  · rfl
  · rintro ⟨d, h⟩
    have h0 : d 0 = 0 := congrFun h 0
    have h1 : d 0 = 1 := congrFun h 1
    omega

/-! ### Which residues, and what inverse? -/

/-- Drill `dev.grp.foundations.units-of-a-monoid.undo/how-many-can-be-undone`. Modulo `8`, `9`, `7` and `15`
there are `4`, `6`, `6` and `8` residues with an inverse for multiplication, and they are those listed in the
explanation. For every `n` the residue of `a` has an inverse exactly when `1` is the greatest common divisor
of `a` and `n`, which is to say that `1` is their only common positive divisor. -/
theorem how_many_can_be_undone :
    ((Finset.univ.filter fun x : ZMod 8 => ∃ y, x * y = 1).card = 4 ∧
      (Finset.univ.filter fun x : ZMod 9 => ∃ y, x * y = 1).card = 6 ∧
      (Finset.univ.filter fun x : ZMod 7 => ∃ y, x * y = 1).card = 6 ∧
      (Finset.univ.filter fun x : ZMod 15 => ∃ y, x * y = 1).card = 8) ∧
    ((Finset.univ.filter fun x : ZMod 8 => ∃ y, x * y = 1) = {1, 3, 5, 7} ∧
      (Finset.univ.filter fun x : ZMod 9 => ∃ y, x * y = 1) = {1, 2, 4, 5, 7, 8} ∧
      (∀ x : ZMod 7, (∃ y, x * y = 1) ↔ x ≠ 0) ∧
      (Finset.univ.filter fun x : ZMod 15 => ∃ y, x * y = 1) = {1, 2, 4, 7, 8, 11, 13, 14}) ∧
    (∀ n a : ℕ, (∃ y : ZMod n, (a : ZMod n) * y = 1) ↔ Nat.gcd a n = 1) ∧
    (∀ n a : ℕ, Nat.gcd a n = 1 ↔ ∀ d : ℕ, d ∣ a → d ∣ n → d = 1) := by
  refine ⟨by decide, by decide, fun n a => ?_, fun n a => ?_⟩
  · rw [← isUnit_iff_exists_inv, ZMod.isUnit_iff_coprime]
  · exact ⟨fun h d ha hn => Nat.dvd_one.1 (h ▸ Nat.dvd_gcd ha hn),
      fun h => h _ (Nat.gcd_dvd_left a n) (Nat.gcd_dvd_right a n)⟩

/-- Drill `dev.grp.foundations.units-of-a-monoid.undo/find-the-inverse`. `7` is the only number from `0` to
`9` whose product with `3` has the residue `1` modulo `10`; `13` is the only one from `0` to `15` for `5`
modulo `16`; and `8` the only one from `0` to `10` for `7` modulo `11`. -/
theorem find_the_inverse :
    ((∀ x : ℤ, 0 ≤ x → x ≤ 10 - 1 → (3 * x ≡ 1 [ZMOD 10] ↔ x = 7)) ∧
      (∀ x : ℤ, 0 ≤ x → x ≤ 16 - 1 → (5 * x ≡ 1 [ZMOD 16] ↔ x = 13)) ∧
      (∀ x : ℤ, 0 ≤ x → x ≤ 11 - 1 → (7 * x ≡ 1 [ZMOD 11] ↔ x = 8))) ∧
    ((3 * 7 = 21 ∧ 21 = 2 * 10 + 1) ∧ (5 * 13 = 65 ∧ 65 = 4 * 16 + 1) ∧
      (7 * 8 = 56 ∧ 56 = 5 * 11 + 1)) := by
  unfold Int.ModEq
  refine ⟨⟨fun x _ _ => ?_, fun x _ _ => ?_, fun x _ _ => ?_⟩, by decide⟩ <;> omega

end Arche.Drills.Items.UndoSteps

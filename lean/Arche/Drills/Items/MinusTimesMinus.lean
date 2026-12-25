import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.MinusTimesMinus

/-!
Certificates for the drills of `library/drills/dev.set.numbers.pairs.minus-times-minus.yaml`.

In the first pile an integer is a class of pairs of natural numbers, as in the questions. Lean's own `ℤ`
is used there only to say which number a class is. In the second pile the integers and the rational
numbers are Lean's `ℤ` and `ℚ`, and the clock with `n` hours is `ZMod n`.
-/

/-! ### Calculate with questions -/

/-- `(m, n)` and `(m', n')` belong to one class if `m + n' = m' + n`. -/
def Rel (x y : ℕ × ℕ) : Prop := x.1 + y.2 = y.1 + x.2

/-- This is an equivalence relation. -/
def pairs : Setoid (ℕ × ℕ) where
  r := Rel
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun h k => by unfold Rel at *; omega }

/-- The classes of pairs. -/
def Z : Type := Quotient pairs

/-- The class `[m, n]` of the pair `(m, n)`. -/
def cls (m n : ℕ) : Z := Quotient.mk pairs (m, n)

theorem cls_eq_iff {m n m' n' : ℕ} : cls m n = cls m' n' ↔ m + n' = m' + n :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := pairs) h⟩

/-- The product `[m, n] · [p, q] = [m p + n q, m q + n p]`. It does not depend on the pairs. -/
def mul : Z → Z → Z :=
  Quotient.map₂ (fun x y => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)) (by
    rintro ⟨m, n⟩ ⟨m', n'⟩ h ⟨p, q⟩ ⟨p', q'⟩ k
    have h : m + n' = m' + n := h
    have k : p + q' = p' + q := k
    change (m * p + n * q) + (m' * q' + n' * p') = (m' * p' + n' * q') + (m * q + n * p)
    zify at h k ⊢
    linear_combination ((p : ℤ) - q) * h + ((m' : ℤ) - n') * k)

/-- The integer `m - n` that the class `[m, n]` stands for. -/
def value : Z → ℤ :=
  Quotient.lift (fun x => (x.1 : ℤ) - x.2) (by
    rintro ⟨m, n⟩ ⟨m', n'⟩ h
    have h : m + n' = m' + n := h
    change (m : ℤ) - n = m' - n'
    omega)

/-- Drill `dev.set.numbers.pairs.minus-times-minus/same-integer`. Of the five pairs exactly the options
0 and 2 belong to the class `[2, 5]`. Option 1 belongs to the opposite number, and option 3 comes from
doubling, which would be right for fractions. -/
theorem same_integer :
    (cls 0 3 = cls 2 5 ∧ cls 5 2 ≠ cls 2 5 ∧ cls 7 10 = cls 2 5 ∧ cls 4 10 ≠ cls 2 5 ∧
      cls 3 4 ≠ cls 2 5) ∧
    (∀ m n m' n' : ℕ, cls m n = cls m' n' ↔ m + n' = m' + n) ∧
    (2 + 3 = 0 + 5 ∧ 2 + 10 = 7 + 5 ∧ 2 + 10 ≠ 4 + 5 ∧ 2 + 4 ≠ 3 + 5) ∧
    (value (cls 2 5) = -3 ∧ value (cls 5 2) = 3) ∧
    ((4, 10) = (2 * 2, 2 * 5) ∧ (4 : ℚ) / 10 = 2 / 5) := by
  refine ⟨?_, fun _ _ _ _ => cls_eq_iff, by decide, ⟨rfl, rfl⟩, rfl, by norm_num⟩
  simp only [ne_eq, cls_eq_iff]
  decide

/-- Drill `dev.set.numbers.pairs.minus-times-minus/product-of-pairs`. The three products are `[k, 0]` or
`[0, k]` exactly for `k = 6`, `6` and `0`. The rule for `mul` is the one of the question, and it is a rule
for classes. Then the calculations of the explanation, and what they say in words: a class stands for the
number `m - n`, different classes for different numbers, and products for products. -/
theorem product_of_pairs :
    (∀ k, mul (cls 0 2) (cls 0 3) = cls k 0 ∨ mul (cls 0 2) (cls 0 3) = cls 0 k ↔ k = 6) ∧
    (∀ k, mul (cls 0 2) (cls 3 0) = cls k 0 ∨ mul (cls 0 2) (cls 3 0) = cls 0 k ↔ k = 6) ∧
    (∀ k, mul (cls 1 1) (cls 4 9) = cls k 0 ∨ mul (cls 1 1) (cls 4 9) = cls 0 k ↔ k = 0) ∧
    (∀ m n p q, mul (cls m n) (cls p q) = cls (m * p + n * q) (m * q + n * p)) ∧
    (mul (cls 0 2) (cls 0 3) = cls 6 0 ∧ mul (cls 0 2) (cls 3 0) = cls 0 6 ∧
      mul (cls 1 1) (cls 4 9) = cls 13 13 ∧ cls 13 13 = cls 0 0) ∧
    (Function.Injective value ∧ ∀ x y, value (mul x y) = value x * value y) ∧
    (value (cls 0 2) = -2 ∧ value (cls 0 3) = -3 ∧ value (cls 3 0) = 3 ∧ value (cls 1 1) = 0 ∧
      value (cls 4 9) = -5) := by
  have rule : ∀ m n p q, mul (cls m n) (cls p q) = cls (m * p + n * q) (m * q + n * p) :=
    fun _ _ _ _ => rfl
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, rule, ⟨rfl, rfl, rfl, cls_eq_iff.2 rfl⟩,
    ⟨?_, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rw [rule, cls_eq_iff, cls_eq_iff]; omega
  · rw [rule, cls_eq_iff, cls_eq_iff]; omega
  · rw [rule, cls_eq_iff, cls_eq_iff]; omega
  · rintro ⟨m, n⟩ ⟨m', n'⟩ h
    have h : (m : ℤ) - n = m' - n' := h
    exact cls_eq_iff.2 (by omega)
  · rintro ⟨m, n⟩ ⟨p, q⟩
    change ((m * p + n * q : ℕ) : ℤ) - (m * q + n * p : ℕ) = ((m : ℤ) - n) * (p - q)
    push_cast
    ring

/-- The rule `F` for pairs gives the same result for every pair of a class. -/
def SameOnClasses {T : Type} (F : ℕ → ℕ → T) : Prop :=
  ∀ m n m' n', cls m n = cls m' n' → F m n = F m' n'

/-- Drill `dev.set.numbers.pairs.minus-times-minus/rules-for-classes`. Exactly the options 1 and 3 give
the same result for every pair of a class. The pairs `(0, 1)` and `(1, 2)` refute the others. One step
along the diagonal keeps the class; there `m + n` grows by `2`, and `[m n, 0]` always changes, but
`[m², n²]` changes only if `m ≠ n`. -/
theorem rules_for_classes :
    (¬ SameOnClasses (fun m n => m + n) ∧ SameOnClasses (fun m n => cls n m) ∧
      ¬ SameOnClasses (fun m n => cls (m * n) 0) ∧ SameOnClasses (fun m n => cls (2 * m) (2 * n)) ∧
      ¬ SameOnClasses (fun m n => cls (m ^ 2) (n ^ 2))) ∧
    (cls 0 1 = cls 1 2 ∧ 0 + 1 ≠ 1 + 2 ∧
      (cls (0 * 1) 0 = cls 0 0 ∧ cls (1 * 2) 0 = cls 2 0 ∧ cls 0 0 ≠ cls 2 0) ∧
      (cls (0 ^ 2) (1 ^ 2) = cls 0 1 ∧ cls (1 ^ 2) (2 ^ 2) = cls 1 4 ∧ cls 0 1 ≠ cls 1 4)) ∧
    (∀ m n, cls (m + 1) (n + 1) = cls m n ∧ (m + 1) + (n + 1) = (m + n) + 2 ∧
      cls ((m + 1) * (n + 1)) 0 ≠ cls (m * n) 0 ∧
      (cls ((m + 1) ^ 2) ((n + 1) ^ 2) ≠ cls (m ^ 2) (n ^ 2) ↔ m ≠ n)) := by
  have e : cls 0 1 = cls 1 2 := cls_eq_iff.2 rfl
  have h1 : cls 0 0 ≠ cls 2 0 := fun h => absurd (cls_eq_iff.1 h) (by decide)
  have h2 : cls 0 1 ≠ cls 1 4 := fun h => absurd (cls_eq_iff.1 h) (by decide)
  refine ⟨⟨fun h => absurd (h _ _ _ _ e) (by decide), fun m n m' n' h => ?_,
    fun h => h1 (h _ _ _ _ e), fun m n m' n' h => ?_, fun h => h2 (h _ _ _ _ e)⟩,
    ⟨e, by decide, ⟨rfl, rfl, h1⟩, rfl, rfl, h2⟩,
    fun m n => ⟨cls_eq_iff.2 (by ring), by ring, fun h => ?_, not_congr ?_⟩⟩
  · have := cls_eq_iff.1 h
    exact cls_eq_iff.2 (by omega)
  · have := cls_eq_iff.1 h
    exact cls_eq_iff.2 (by omega)
  · have := cls_eq_iff.1 h
    ring_nf at this
    omega
  · rw [cls_eq_iff]
    constructor <;> intro h
    · ring_nf at h
      omega
    · rw [h]
      ring

/-! ### Fractions as classes -/

/-- The rule `F` for pairs of integers, the second not `0`, gives a map on the rational numbers. -/
def GivesMap {T : Type} (F : ℤ → ℤ → T) : Prop :=
  ∃ f : ℚ → T, ∀ a b : ℤ, b ≠ 0 → f (a / b) = F a b

/-- Drill `dev.set.numbers.pairs.minus-times-minus/which-rules-survive`. Exactly the options 1 and 2 give
a map on the rational numbers. To give a map is the same as not to depend on the pair. The fractions
`1/2` and `2/4` refute the others. If both numbers are multiplied by `k ≠ 0`, the results of options 1
and 2 stay the same, and this is enough: two pairs name one number exactly if they have a common
multiple. -/
theorem which_rules_survive :
    (¬ GivesMap (fun a b => a + b) ∧ GivesMap (fun a b => (a ^ 2 / b ^ 2 : ℚ)) ∧
      GivesMap (fun a b => ((a - b) / b : ℚ)) ∧ ¬ GivesMap (fun a b => ((a + 1) / b : ℚ))) ∧
    (∀ (T : Type) (F : ℤ → ℤ → T), GivesMap F ↔
      ∀ a b c d : ℤ, b ≠ 0 → d ≠ 0 → (a / b : ℚ) = c / d → F a b = F c d) ∧
    ((1 / 2 : ℚ) = 2 / 4 ∧ (1 + 2 = 3 ∧ 2 + 4 = 6) ∧
      ((1 + 1) / 2 : ℚ) = 1 ∧ ((2 + 1) / 4 : ℚ) = 3 / 4 ∧ (1 : ℚ) ≠ 3 / 4) ∧
    (∀ a b k : ℤ, b ≠ 0 → k ≠ 0 →
      (k * a) ^ 2 = k ^ 2 * a ^ 2 ∧ (k * b) ^ 2 = k ^ 2 * b ^ 2 ∧
      ((k * a) ^ 2 / (k * b) ^ 2 : ℚ) = a ^ 2 / b ^ 2 ∧
      ((k * a - k * b) / (k * b) : ℚ) = (a - b) / b) ∧
    (∀ a b c d : ℤ, b ≠ 0 → d ≠ 0 →
      ((a / b : ℚ) = c / d ↔ a * d = c * b) ∧
      ((a / b : ℚ) = c / d ↔ ∃ k l : ℤ, k ≠ 0 ∧ l ≠ 0 ∧ k * a = l * c ∧ k * b = l * d)) := by
  have half : ((1 : ℤ) / (2 : ℤ) : ℚ) = (2 : ℤ) / (4 : ℤ) := by norm_num
  have cross : ∀ a b c d : ℤ, b ≠ 0 → d ≠ 0 → ((a / b : ℚ) = c / d ↔ a * d = c * b) := by
    intro a b c d hb hd
    rw [div_eq_div_iff (Int.cast_ne_zero.2 hb) (Int.cast_ne_zero.2 hd)]
    exact_mod_cast Iff.rfl
  refine ⟨⟨?_, ⟨fun x => x ^ 2, fun a b _ => div_pow _ _ _⟩, ⟨fun x => x - 1, fun a b hb => ?_⟩, ?_⟩,
    fun T F => ⟨?_, fun h => ⟨fun x => F x.num x.den, fun a b hb => ?_⟩⟩, by norm_num,
    fun a b k hb hk => ?_, fun a b c d hb hd => ⟨cross a b c d hb hd, ?_⟩⟩
  · rintro ⟨f, hf⟩
    have h := (hf 1 2 (by decide)).symm.trans ((congrArg f half).trans (hf 2 4 (by decide)))
    exact absurd h (by decide)
  · have hb : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
    field_simp
  · rintro ⟨f, hf⟩
    have h := (hf 1 2 (by decide)).symm.trans ((congrArg f half).trans (hf 2 4 (by decide)))
    norm_num at h
  · rintro ⟨f, hf⟩ a b c d hb hd h
    rw [← hf a b hb, ← hf c d hd, h]
  · refine h _ _ _ _ (Int.natCast_ne_zero.2 (Rat.den_nz _)) hb ?_
    rw [Int.cast_natCast]
    exact Rat.num_div_den _
  · have hb : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
    have hk : (k : ℚ) ≠ 0 := Int.cast_ne_zero.2 hk
    refine ⟨by ring, by ring, ?_, ?_⟩ <;> field_simp
  · rw [cross a b c d hb hd]
    constructor
    · exact fun h => ⟨d, b, hd, hb, by linarith, by ring⟩
    · rintro ⟨k, l, hk, -, h1, h2⟩
      refine mul_left_cancel₀ hk ?_
      linear_combination d * h1 - c * h2

/-- Pairs of hours on the clock with `6` hours, the second not `0`. -/
abbrev ClockPair : Type := {x : ZMod 6 × ZMod 6 // x.2 ≠ 0}

/-- `(a, b) ∼ (c, d)` means `a d = c b`. -/
def Sim (x y : ClockPair) : Prop := x.1.1 * y.1.2 = y.1.1 * x.1.2

/-- Drill `dev.set.numbers.pairs.minus-times-minus/clocks-with-denominators`. In the order of the options:
`1 ≠ 3` on the clock; both calculations are right; `∼` is no equivalence relation, and `3` cannot be
cancelled; so option 3 is false. Sums and products are the remainders on division by `6`. What fails is
only the third law: `(1, 1) ∼ (3, 1)` is false. In every commutative ring one may pass over a middle pair
whose second number can be cancelled. -/
theorem clocks_with_denominators :
    (1 : ZMod 6) ≠ 3 ∧
    (Sim ⟨(1, 1), by decide⟩ ⟨(3, 3), by decide⟩ ∧ Sim ⟨(3, 3), by decide⟩ ⟨(3, 1), by decide⟩) ∧
    (¬ Equivalence Sim ∧ (3 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) * 1 = 3 * 3 ∧
      ¬ ∀ x y : ZMod 6, 3 * x = 3 * y → x = y) ∧
    (¬ Sim ⟨(1, 1), by decide⟩ ⟨(3, 1), by decide⟩ ∧ (∀ x, Sim x x) ∧ (∀ x y, Sim x y → Sim y x) ∧
      ¬ ∀ x y z, Sim x y → Sim y z → Sim x z) ∧
    (9 % 6 = 3 ∧ ∀ x y : ZMod 6, (x + y).val = (x.val + y.val) % 6 ∧
      (x * y).val = (x.val * y.val) % 6) ∧
    (∀ (R : Type*) [CommRing R] (a b c d e f : R), (∀ x y : R, x * d = y * d → x = y) →
      a * d = c * b → c * f = e * d → a * f = e * b) := by
  have s1 : Sim ⟨(1, 1), by decide⟩ ⟨(3, 3), by decide⟩ := by unfold Sim; decide
  have s2 : Sim ⟨(3, 3), by decide⟩ ⟨(3, 1), by decide⟩ := by unfold Sim; decide
  have s3 : ¬ Sim ⟨(1, 1), by decide⟩ ⟨(3, 1), by decide⟩ := by unfold Sim; decide
  refine ⟨by decide, ⟨s1, s2⟩, ⟨fun h => s3 (h.trans s1 s2), by decide, by decide, by decide⟩,
    ⟨s3, fun _ => rfl, fun _ _ h => h.symm, fun h => s3 (h _ _ _ s1 s2)⟩,
    ⟨rfl, fun x y => ⟨ZMod.val_add x y, ZMod.val_mul x y⟩⟩, ?_⟩
  intro R _ a b c d e f hd h1 h2
  refine hd _ _ ?_
  linear_combination f * h1 + b * h2

/-- Drill `dev.set.numbers.pairs.minus-times-minus/from-the-laws-alone`. The options 0, 1 and 3 hold in
every commutative ring, for all elements. Option 2 fails on the clock with `6` hours, where
`2 · 3 = 0`, and option 4 on the clock with `2` hours, where `1 + 1 = 0`; both clocks are commutative
rings. Then the steps of the explanation. -/
theorem from_the_laws_alone :
    ((∀ (R : Type*) [CommRing R] (x : R), x * 0 = 0) ∧
      (∀ (R : Type*) [CommRing R] (x y : R), (-x) * y = -(x * y)) ∧
      (¬ ∀ (R : Type) [CommRing R] (x y : R), x * y = 0 → x = 0 ∨ y = 0) ∧
      (∀ (R : Type*) [CommRing R] (x y : R), (-x) * (-y) = x * y) ∧
      ¬ ∀ (R : Type) [CommRing R] (x : R), x + x = 0 → x = 0) ∧
    (∀ (R : Type*) [CommRing R] (x y : R), x * y + (-x) * y = (x + (-x)) * y ∧
      (x + (-x)) * y = 0 ∧ (-x) * (-y) = -(x * (-y)) ∧ -(x * (-y)) = -(-(x * y))) ∧
    ((2 : ZMod 6) * 3 = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0) ∧
    ((1 : ZMod 2) + 1 = 0 ∧ (1 : ZMod 2) ≠ 0) := by
  refine ⟨⟨fun R _ x => mul_zero x, fun R _ x y => neg_mul x y, fun h => ?_,
    fun R _ x y => neg_mul_neg x y, fun h => ?_⟩,
    fun R _ x y => ⟨by ring, by ring, by ring, by ring⟩, by decide, by decide⟩
  · exact absurd (h (ZMod 6) 2 3 (by decide)) (by decide)
  · exact absurd (h (ZMod 2) 1 (by decide)) (by decide)

end Arche.Drills.Items.MinusTimesMinus

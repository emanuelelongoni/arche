import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Arche.Lessons.First.W1Numbers.Integers

/-!
The rational numbers as classes of pairs of integers with nonzero second entry, with the sum, the
product and the order of the atom set.numbers.rationals. The integers are Lean's `ℤ`; Lean's own
`ℚ` is used only for the last problem. Then the pair of two zeros, and the wrong sum of fractions.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Numbers.Rationals

open Integers (CommRingLaws OrderLaws)

universe u

/-! ### Pairs -/

/-- Pairs of integers with second entry not zero. -/
abbrev Pair : Type := {x : ℤ × ℤ // x.2 ≠ 0}

/-- `(a,b) ∼ (c,d)` means `ad = cb`. -/
def Rel (x y : Pair) : Prop := x.1.1 * y.1.2 = y.1.1 * x.1.2

/-- The rule for sums on pairs. -/
def addP (x y : Pair) : Pair :=
  ⟨(x.1.1 * y.1.2 + y.1.1 * x.1.2, x.1.2 * y.1.2), mul_ne_zero x.2 y.2⟩

/-- The rule for products on pairs. -/
def mulP (x y : Pair) : Pair := ⟨(x.1.1 * y.1.1, x.1.2 * y.1.2), mul_ne_zero x.2 y.2⟩

/-- The rule for the order on pairs. It is used for positive denominators only. -/
def LeP (x y : Pair) : Prop := x.1.1 * y.1.2 ≤ y.1.1 * x.1.2

/-- Step 1. The relation is an equivalence relation. -/
theorem rel_equivalence : Equivalence Rel where
  refl _ := rfl
  symm h := h.symm
  trans := by
    rintro ⟨⟨a, b⟩, hb⟩ ⟨⟨c, d⟩, hd⟩ ⟨⟨e, f⟩, hf⟩ (h : a * d = c * b) (k : c * f = e * d)
    show a * f = e * b
    have z : (a * f - e * b) * d = 0 := by linear_combination f * h + b * k
    exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right hd)

/-- Step 2, sums, first pair. -/
theorem addP_left {x x' : Pair} (h : Rel x x') (y : Pair) : Rel (addP x y) (addP x' y) := by
  obtain ⟨⟨a, b⟩, hb⟩ := x
  obtain ⟨⟨a', b'⟩, hb'⟩ := x'
  obtain ⟨⟨c, d⟩, hd⟩ := y
  have h : a * b' = a' * b := h
  show (a * d + c * b) * (b' * d) = (a' * d + c * b') * (b * d)
  linear_combination d ^ 2 * h

/-- Step 2, products, first pair. -/
theorem mulP_left {x x' : Pair} (h : Rel x x') (y : Pair) : Rel (mulP x y) (mulP x' y) := by
  obtain ⟨⟨a, b⟩, hb⟩ := x
  obtain ⟨⟨a', b'⟩, hb'⟩ := x'
  obtain ⟨⟨c, d⟩, hd⟩ := y
  have h : a * b' = a' * b := h
  show a * c * (b' * d) = a' * c * (b * d)
  linear_combination c * d * h

theorem addP_comm (x y : Pair) : addP x y = addP y x := by
  apply Subtype.ext
  ext <;> simp only [addP] <;> ring

theorem mulP_comm (x y : Pair) : mulP x y = mulP y x := by
  apply Subtype.ext
  ext <;> simp only [mulP] <;> ring

/-- Step 2. The sum does not depend on the pairs. -/
theorem addP_congr {x x' y y' : Pair} (h : Rel x x') (k : Rel y y') :
    Rel (addP x y) (addP x' y') := by
  refine rel_equivalence.trans (addP_left h y) ?_
  rw [addP_comm x' y, addP_comm x' y']
  exact addP_left k x'

/-- Step 2. The product does not depend on the pairs. -/
theorem mulP_congr {x x' y y' : Pair} (h : Rel x x') (k : Rel y y') :
    Rel (mulP x y) (mulP x' y') := by
  refine rel_equivalence.trans (mulP_left h y) ?_
  rw [mulP_comm x' y, mulP_comm x' y']
  exact mulP_left k x'

/-- Step 4. One direction of the independence of the order: multiply by the new positive
denominators and cancel the old ones. -/
theorem leP_of {x x' y y' : Pair} (hx : 0 < x.1.2) (hx' : 0 < x'.1.2) (hy : 0 < y.1.2)
    (hy' : 0 < y'.1.2) (h : Rel x x') (k : Rel y y') (l : LeP x y) : LeP x' y' := by
  obtain ⟨⟨a, b⟩, hb⟩ := x
  obtain ⟨⟨a', b'⟩, hb'⟩ := x'
  obtain ⟨⟨c, d⟩, hd⟩ := y
  obtain ⟨⟨c', d'⟩, hd'⟩ := y'
  simp only [Rel, LeP] at *
  have first : a' * d ≤ c * b' := by
    refine le_of_mul_le_mul_right ?_ hx
    calc a' * d * b = a * d * b' := by linear_combination -d * h
      _ ≤ c * b * b' := mul_le_mul_of_nonneg_right l hx'.le
      _ = c * b' * b := by ring
  refine le_of_mul_le_mul_right ?_ hy
  calc a' * d' * d = a' * d * d' := by ring
    _ ≤ c * b' * d' := mul_le_mul_of_nonneg_right first hy'.le
    _ = c' * b' * d := by linear_combination b' * k

/-- Step 4. The order does not depend on the pairs, as long as the denominators are positive. -/
theorem leP_congr {x x' y y' : Pair} (hx : 0 < x.1.2) (hx' : 0 < x'.1.2) (hy : 0 < y.1.2)
    (hy' : 0 < y'.1.2) (h : Rel x x') (k : Rel y y') : LeP x y ↔ LeP x' y' :=
  ⟨leP_of hx hx' hy hy' h k,
    leP_of hx' hx hy' hy (rel_equivalence.symm h) (rel_equivalence.symm k)⟩

/-! ### The rational numbers -/

instance pairs : Setoid Pair := ⟨Rel, rel_equivalence⟩

/-- A rational number is a class of pairs. -/
def Q : Type := Quotient pairs

/-- `frac a b hb` is the class of the pair `(a,b)`. -/
def frac (a b : ℤ) (hb : b ≠ 0) : Q := Quotient.mk pairs ⟨(a, b), hb⟩

theorem frac_eq_iff {a b c d : ℤ} {hb : b ≠ 0} {hd : d ≠ 0} :
    frac a b hb = frac c d hd ↔ a * d = c * b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := pairs) h⟩

theorem exists_frac (x : Q) : ∃ (a b : ℤ) (hb : b ≠ 0), x = frac a b hb := by
  induction x using Quotient.inductionOn with
  | h p => exact ⟨p.1.1, p.1.2, p.2, rfl⟩

/-- Every rational number can be written with a positive denominator. -/
theorem exists_pos (x : Q) : ∃ (a b : ℤ) (hb : 0 < b), x = frac a b hb.ne' := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac x
  rcases lt_or_gt_of_ne hb with h | h
  · exact ⟨-a, -b, neg_pos.2 h, frac_eq_iff.2 (by ring)⟩
  · exact ⟨a, b, h, rfl⟩

instance : Zero Q := ⟨frac 0 1 one_ne_zero⟩
instance : One Q := ⟨frac 1 1 one_ne_zero⟩
instance : Add Q := ⟨Quotient.map₂ addP fun _ _ h _ _ k => addP_congr h k⟩
instance : Mul Q := ⟨Quotient.map₂ mulP fun _ _ h _ _ k => mulP_congr h k⟩

/-- `x ≤ y` if `ad ≤ cb` for fractions `x = a/b` and `y = c/d` with positive denominators; by
`le_frac` it does not matter which. -/
instance : LE Q := ⟨fun x y => ∃ (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d),
  x = frac a b hb.ne' ∧ y = frac c d hd.ne' ∧ a * d ≤ c * b⟩

/-- As in set.numbers.rings, `x < y` means `x ≤ y` and `x ≠ y`. -/
instance : LT Q := ⟨fun x y => x ≤ y ∧ x ≠ y⟩

theorem add_frac (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) :
    frac a b hb + frac c d hd = frac (a * d + c * b) (b * d) (mul_ne_zero hb hd) := rfl

theorem mul_frac (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) :
    frac a b hb * frac c d hd = frac (a * c) (b * d) (mul_ne_zero hb hd) := rfl

theorem zero_def : (0 : Q) = frac 0 1 one_ne_zero := rfl
theorem one_def : (1 : Q) = frac 1 1 one_ne_zero := rfl

theorem le_frac {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) :
    frac a b hb.ne' ≤ frac c d hd.ne' ↔ a * d ≤ c * b := by
  constructor
  · rintro ⟨a', b', c', d', hb', hd', h, k, l⟩
    exact (leP_congr (x := ⟨(a, b), hb.ne'⟩) (x' := ⟨(a', b'), hb'.ne'⟩) (y := ⟨(c, d), hd.ne'⟩)
      (y' := ⟨(c', d'), hd'.ne'⟩) hb hb' hd hd' (frac_eq_iff.1 h) (frac_eq_iff.1 k)).2 l
  · exact fun l => ⟨a, b, c, d, hb, hd, rfl, rfl, l⟩

theorem lt_frac {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) :
    frac a b hb.ne' < frac c d hd.ne' ↔ a * d < c * b :=
  (and_congr (le_frac hb hd) (not_congr frac_eq_iff)).trans lt_iff_le_and_ne.symm

/-- Step 3. The rational numbers are a commutative ring. -/
theorem ring_laws : CommRingLaws Q where
  add_assoc x y z := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    obtain ⟨c, d, hd, rfl⟩ := exists_frac y
    obtain ⟨e, f, hf, rfl⟩ := exists_frac z
    simp only [add_frac, frac_eq_iff]
    ring
  add_comm x y := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    obtain ⟨c, d, hd, rfl⟩ := exists_frac y
    simp only [add_frac, frac_eq_iff]
    ring
  add_zero x := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    simp only [zero_def, add_frac, frac_eq_iff]
    ring
  exists_neg x := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    refine ⟨frac (-a) b hb, ?_⟩
    simp only [zero_def, add_frac, frac_eq_iff]
    ring
  mul_assoc x y z := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    obtain ⟨c, d, hd, rfl⟩ := exists_frac y
    obtain ⟨e, f, hf, rfl⟩ := exists_frac z
    simp only [mul_frac, frac_eq_iff]
    ring
  mul_comm x y := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    obtain ⟨c, d, hd, rfl⟩ := exists_frac y
    simp only [mul_frac, frac_eq_iff]
    ring
  mul_one x := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    simp only [one_def, mul_frac, frac_eq_iff]
    ring
  mul_add x y z := by
    obtain ⟨a, b, hb, rfl⟩ := exists_frac x
    obtain ⟨c, d, hd, rfl⟩ := exists_frac y
    obtain ⟨e, f, hf, rfl⟩ := exists_frac z
    simp only [mul_frac, add_frac, frac_eq_iff]
    ring

theorem zero_ne_one' : (0 : Q) ≠ 1 := fun h => by
  have := frac_eq_iff.1 h
  omega

/-- Step 3. For `a ≠ 0` the product of `a/b` and `b/a` is `1`. -/
theorem mul_flip (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : frac a b hb * frac b a ha = 1 := by
  rw [mul_frac, one_def, frac_eq_iff]
  ring

/-- Step 3. Every element other than `0` has an inverse. -/
theorem exists_inv (x : Q) (hx : x ≠ 0) : ∃ y, x * y = 1 := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac x
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (frac_eq_iff.2 (by ring))
  exact ⟨frac b a ha, mul_flip a b ha hb⟩

/-- The inverse of `a/b` is `b/a` and nothing else. -/
theorem flip_unique (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (y : Q) (h : frac a b hb * y = 1) :
    y = frac b a ha := by
  have L := ring_laws
  rw [← L.mul_one y, ← mul_flip a b ha hb, ← L.mul_assoc, L.mul_comm y, h, L.mul_comm, L.mul_one]

/-- Step 4. The order makes the rational numbers an ordered field. -/
theorem order_laws : OrderLaws Q where
  refl x := by
    obtain ⟨a, b, hb, rfl⟩ := exists_pos x
    exact (le_frac hb hb).2 le_rfl
  antisymm x y := by
    obtain ⟨a, b, hb, rfl⟩ := exists_pos x
    obtain ⟨c, d, hd, rfl⟩ := exists_pos y
    exact fun h k => frac_eq_iff.2 (le_antisymm ((le_frac hb hd).1 h) ((le_frac hd hb).1 k))
  trans x y z := by
    obtain ⟨a, b, hb, rfl⟩ := exists_pos x
    obtain ⟨c, d, hd, rfl⟩ := exists_pos y
    obtain ⟨e, f, hf, rfl⟩ := exists_pos z
    rw [le_frac hb hd, le_frac hd hf, le_frac hb hf]
    intro h k
    refine le_of_mul_le_mul_right ?_ hd
    calc a * f * d = a * d * f := by ring
      _ ≤ c * b * f := mul_le_mul_of_nonneg_right h hf.le
      _ = c * f * b := by ring
      _ ≤ e * d * b := mul_le_mul_of_nonneg_right k hb.le
      _ = e * b * d := by ring
  total x y := by
    obtain ⟨a, b, hb, rfl⟩ := exists_pos x
    obtain ⟨c, d, hd, rfl⟩ := exists_pos y
    rw [le_frac hb hd, le_frac hd hb]
    exact le_total _ _
  add_le x y z := by
    obtain ⟨a, b, hb, rfl⟩ := exists_pos x
    obtain ⟨c, d, hd, rfl⟩ := exists_pos y
    obtain ⟨e, f, hf, rfl⟩ := exists_pos z
    rw [le_frac hb hd, add_frac, add_frac, le_frac (mul_pos hb hf) (mul_pos hd hf)]
    intro h
    have := mul_le_mul_of_nonneg_right h (mul_pos hf hf).le
    linarith
  mul_nonneg x y := by
    obtain ⟨a, b, hb, rfl⟩ := exists_pos x
    obtain ⟨c, d, hd, rfl⟩ := exists_pos y
    rw [zero_def, mul_frac, le_frac one_pos hb, le_frac one_pos hd,
      le_frac one_pos (mul_pos hb hd)]
    intro h k
    have := mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ c by linarith)
    linarith

/-- An integer as a rational number, `a ↦ a/1`. -/
def ofInt (a : ℤ) : Q := frac a 1 one_ne_zero

theorem ofInt_injective : Function.Injective ofInt := fun a c h => by
  have := frac_eq_iff.1 h
  linarith

theorem ofInt_add (a c : ℤ) : ofInt (a + c) = ofInt a + ofInt c :=
  frac_eq_iff.2 (by ring)

theorem ofInt_mul (a c : ℤ) : ofInt (a * c) = ofInt a * ofInt c :=
  frac_eq_iff.2 (by ring)

theorem ofInt_le (a c : ℤ) : ofInt a ≤ ofInt c ↔ a ≤ c :=
  (le_frac one_pos one_pos).trans (by rw [mul_one, mul_one])

/-- Step 5. Every rational number is less than some natural number. -/
theorem exists_nat_gt' (x : Q) : ∃ n : ℕ, x < ofInt n := by
  obtain ⟨a, b, hb, rfl⟩ := exists_pos x
  rcases le_or_gt a 0 with ha | ha
  · exact ⟨1, (lt_frac hb one_pos).2 (by push_cast; linarith)⟩
  · refine ⟨a.toNat + 1, (lt_frac hb one_pos).2 ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg ha.le]
    have : a * 1 ≤ a * b := mul_le_mul_of_nonneg_left hb ha.le
    linarith

/-! ### Inside every ordered field -/

section Field

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Step 6. An integer other than `0` does not become `0` in `K`. -/
theorem cast_ne {b : ℤ} (hb : b ≠ 0) : (b : K) ≠ 0 := Int.cast_ne_zero.2 hb

/-- Step 6. The map `a/b ↦ j(a) j(b)⁻¹`; its value does not depend on the fraction. -/
def emb (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Q → K :=
  Quotient.lift (fun p : Pair => (p.1.1 : K) * (p.1.2 : K)⁻¹) (by
    rintro ⟨⟨a, b⟩, hb⟩ ⟨⟨c, d⟩, hd⟩ (h : a * d = c * b)
    have h' : (a : K) * d = c * b := by exact_mod_cast h
    have hb' : (b : K) ≠ 0 := cast_ne hb
    have hd' : (d : K) ≠ 0 := cast_ne hd
    show (a : K) * (b : K)⁻¹ = c * (d : K)⁻¹
    field_simp
    linear_combination h')

theorem emb_frac (a b : ℤ) (hb : b ≠ 0) : emb K (frac a b hb) = (a : K) * (b : K)⁻¹ := rfl

theorem emb_one : emb K 1 = 1 := by
  rw [one_def, emb_frac]
  simp

theorem emb_add (x y : Q) : emb K (x + y) = emb K x + emb K y := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac x
  obtain ⟨c, d, hd, rfl⟩ := exists_frac y
  have hb' : (b : K) ≠ 0 := cast_ne hb
  have hd' : (d : K) ≠ 0 := cast_ne hd
  simp only [add_frac, emb_frac]
  push_cast
  field_simp

theorem emb_mul (x y : Q) : emb K (x * y) = emb K x * emb K y := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac x
  obtain ⟨c, d, hd, rfl⟩ := exists_frac y
  simp only [mul_frac, emb_frac]
  push_cast
  rw [mul_inv]
  ring

/-- Step 6. If `x < y`, then `y = x + n/m` with `n, m > 0`, and `n/m` has a positive value. -/
theorem emb_lt {x y : Q} (h : x < y) : emb K x < emb K y := by
  obtain ⟨a, b, hb, rfl⟩ := exists_pos x
  obtain ⟨c, d, hd, rfl⟩ := exists_pos y
  have hn : 0 < c * b - a * d := sub_pos.2 ((lt_frac hb hd).1 h)
  have hm : 0 < b * d := mul_pos hb hd
  have e : frac c d hd.ne' = frac a b hb.ne' + frac (c * b - a * d) (b * d) hm.ne' := by
    rw [add_frac, frac_eq_iff]
    ring
  rw [e, emb_add, emb_frac (c * b - a * d)]
  exact lt_add_of_pos_right _ (mul_pos (Int.cast_pos.2 hn) (inv_pos.2 (Int.cast_pos.2 hm)))

/-- Step 6. In particular the map is injective. -/
theorem emb_injective : Function.Injective (emb K) := by
  intro x y h
  by_contra ne
  rcases order_laws.total x y with l | l
  · exact (emb_lt (K := K) ⟨l, ne⟩).ne h
  · exact (emb_lt (K := K) ⟨l, Ne.symm ne⟩).ne' h

/-- Step 6. The conditions leave no choice: they fix the values at `0`, at the natural numbers,
at their negatives and at quotients. -/
theorem emb_unique (j : Q → K) (one : j 1 = 1) (add : ∀ x y, j (x + y) = j x + j y)
    (mul : ∀ x y, j (x * y) = j x * j y) : j = emb K := by
  have zero : j (ofInt 0) = 0 := by
    have := add (ofInt 0) (ofInt 0)
    rw [← ofInt_add, add_zero] at this
    exact left_eq_add.1 this
  have nat : ∀ n : ℕ, j (ofInt n) = n := by
    intro n
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      have : j (ofInt 1) = 1 := one
      push_cast
      rw [ofInt_add, add, ih, this]
  have int : ∀ a : ℤ, j (ofInt a) = a := by
    intro a
    obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
    · simpa using nat n
    · have := add (ofInt (-n)) (ofInt n)
      rw [← ofInt_add, neg_add_cancel, zero, nat] at this
      push_cast
      exact eq_neg_of_add_eq_zero_left this.symm
  funext x
  obtain ⟨a, b, hb, rfl⟩ := exists_frac x
  have e : frac a b hb * ofInt b = ofInt a := frac_eq_iff.2 (by ring)
  have := mul (frac a b hb) (ofInt b)
  rw [e, int, int] at this
  rw [emb_frac, this, mul_assoc, mul_inv_cancel₀ (cast_ne hb), mul_one]

end Field

/-- **set.numbers.rationals-work.proof.** All parts of set.numbers.rationals-work for the set `Q`
of classes of pairs of integers. -/
theorem rationals_work :
    -- (a) the relation is an equivalence relation, and the rules do not depend on the pairs
    Equivalence Rel ∧
    (∀ x x' y y' : Pair, Rel x x' → Rel y y' →
      Rel (addP x y) (addP x' y') ∧ Rel (mulP x y) (mulP x' y') ∧
      (0 < x.1.2 → 0 < x'.1.2 → 0 < y.1.2 → 0 < y'.1.2 → (LeP x y ↔ LeP x' y'))) ∧
    -- the rational numbers are the classes, with the sum, the product and the order of the rules
    (∀ x : Q, ∃ (a b : ℤ) (hb : 0 < b), x = frac a b hb.ne') ∧
    (∀ (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0),
      (frac a b hb = frac c d hd ↔ a * d = c * b) ∧
      frac a b hb + frac c d hd = frac (a * d + c * b) (b * d) (mul_ne_zero hb hd) ∧
      frac a b hb * frac c d hd = frac (a * c) (b * d) (mul_ne_zero hb hd)) ∧
    (∀ (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d),
      frac a b hb.ne' ≤ frac c d hd.ne' ↔ a * d ≤ c * b) ∧
    -- (b) an ordered field
    CommRingLaws Q ∧ OrderLaws Q ∧
    (0 : Q) = frac 0 1 one_ne_zero ∧ (1 : Q) = frac 1 1 one_ne_zero ∧
    (0 : Q) ≠ 1 ∧ (∀ x : Q, x ≠ 0 → ∃ y, x * y = 1) ∧
    (∀ (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0), frac a b hb * frac b a ha = 1 ∧
      ∀ y, frac a b hb * y = 1 → y = frac b a ha) ∧
    -- (c) the integers in the rational numbers
    Function.Injective (fun a : ℤ => frac a 1 one_ne_zero) ∧
    (∀ a c : ℤ, frac (a + c) 1 one_ne_zero = frac a 1 one_ne_zero + frac c 1 one_ne_zero ∧
      frac (a * c) 1 one_ne_zero = frac a 1 one_ne_zero * frac c 1 one_ne_zero ∧
      (frac a 1 one_ne_zero ≤ frac c 1 one_ne_zero ↔ a ≤ c)) ∧
    (∀ x : Q, ∃ n : ℕ, x ≤ frac n 1 one_ne_zero ∧ x ≠ frac n 1 one_ne_zero) ∧
    -- (d) inside every ordered field
    (∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (∃! j : Q → K, j 1 = 1 ∧ (∀ x y, j (x + y) = j x + j y) ∧
        ∀ x y, j (x * y) = j x * j y) ∧
      ∀ j : Q → K, j 1 = 1 → (∀ x y, j (x + y) = j x + j y) → (∀ x y, j (x * y) = j x * j y) →
        Function.Injective j ∧ ∀ x y : Q, x ≤ y ∧ x ≠ y → j x < j y) := by
  refine ⟨rel_equivalence, fun _ _ _ _ h k => ⟨addP_congr h k, mulP_congr h k,
      fun hx hx' hy hy' => leP_congr hx hx' hy hy' h k⟩, exists_pos,
    fun _ _ _ _ _ _ => ⟨frac_eq_iff, rfl, rfl⟩, fun _ _ _ _ => le_frac,
    ring_laws, order_laws, rfl, rfl, zero_ne_one', exists_inv,
    fun a b ha hb => ⟨mul_flip a b ha hb, flip_unique a b ha hb⟩,
    ofInt_injective, fun a c => ⟨ofInt_add a c, ofInt_mul a c, ofInt_le a c⟩, exists_nat_gt', ?_⟩
  intro K _ _ _
  refine ⟨⟨emb K, ⟨emb_one, emb_add, emb_mul⟩, fun j h => emb_unique j h.1 h.2.1 h.2.2⟩, ?_⟩
  intro j one add mul
  rw [emb_unique j one add mul]
  exact ⟨emb_injective, fun _ _ => emb_lt⟩

/-! ### Zero as a denominator -/

/-- The relation `ad = cb` on all pairs of integers. -/
def Cross (x y : ℤ × ℤ) : Prop := x.1 * y.2 = y.1 * x.2

/-- The middle denominator can be cancelled if it is not zero. -/
theorem cross_trans_of_ne {x y z : ℤ × ℤ} (hy : y.2 ≠ 0) (h : Cross x y) (k : Cross y z) :
    Cross x z := by
  simp only [Cross] at *
  have e : (x.1 * z.2 - z.1 * x.2) * y.2 = 0 := by linear_combination z.2 * h + x.2 * k
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right hy)

/-- Away from `(0,0)`, only pairs with second entry `0` are related to one of these. -/
theorem cross_zero {x y : ℤ × ℤ} (hy : y ≠ (0, 0)) (h0 : y.2 = 0) (h : Cross x y) : x.2 = 0 := by
  simp only [Cross, h0, mul_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left fun h1 => hy (Prod.ext h1 h0)

/-- **set.numbers.false-zero-denominator.witness.** The pair `(0,0)` destroys transitivity; without
it the relation is an equivalence relation with one new class, to which the sum does not extend. -/
theorem false_zero_denominator :
    -- the claim is false; the relation is reflexive and symmetric but not transitive
    ¬ Equivalence Cross ∧ (∀ x, Cross x x) ∧ (∀ x y, Cross x y → Cross y x) ∧
    -- every pair is related to (0,0), but (1,1) and (0,1) are not related
    (∀ x, Cross x (0, 0)) ∧ Cross (1, 1) (0, 0) ∧ Cross (0, 0) (0, 1) ∧ ¬ Cross (1, 1) (0, 1) ∧
    -- cancelling the middle denominator is right if it is not zero
    (∀ x y z : ℤ × ℤ, y.2 ≠ 0 → Cross x y → Cross y z → Cross x z) ∧
    -- without (0,0) there is an equivalence relation
    Equivalence (fun x y : {x : ℤ × ℤ // x ≠ (0, 0)} => Cross x.1 y.1) ∧
    -- the pairs (a,0) with a ≠ 0 form one class
    (∀ x : ℤ × ℤ, x ≠ (0, 0) → (Cross x (1, 0) ↔ ∃ a : ℤ, a ≠ 0 ∧ x = (a, 0))) ∧
    -- the rule for sums gives (0,0) for two members of this class
    (∀ a c : ℤ, ((a * 0 + c * 0, 0 * 0) : ℤ × ℤ) = (0, 0)) := by
  have no : ¬ Cross (1, 1) (0, 1) := by simp [Cross]
  have all : ∀ x, Cross x (0, 0) := fun x => by simp [Cross]
  refine ⟨fun h => no (h.trans (all _) (h.symm (all _))), fun _ => rfl, fun _ _ h => h.symm, all,
    all _, Eq.symm (all (0, 1)), no, fun _ _ _ => cross_trans_of_ne,
    ⟨fun _ => rfl, fun h => h.symm, ?_⟩,
    ?_, fun a c => by simp⟩
  · intro x y z h k
    by_cases hy : y.1.2 = 0
    · have hx := cross_zero y.2 hy h
      have hz := cross_zero y.2 hy k.symm
      show x.1.1 * z.1.2 = z.1.1 * x.1.2
      rw [hx, hz, mul_zero, mul_zero]
    · exact cross_trans_of_ne hy h k
  · rintro ⟨a, b⟩ hx
    constructor
    · intro h
      obtain rfl : b = 0 := cross_zero (y := (1, 0)) (by simp) rfl h
      exact ⟨a, fun ha => hx (by rw [ha]), rfl⟩
    · rintro ⟨c, _, e⟩
      rw [e]
      simp [Cross]

/-! ### Adding tops and bottoms -/

/-- Step 1. `1/2 = 2/4`, but the results `2/3` and `3/5` are different. -/
theorem no_operation : ¬ ∃ op : ℚ → ℚ → ℚ, ∀ a b c d : ℤ, 0 < b → 0 < d →
    op ((a : ℚ) / b) ((c : ℚ) / d) = ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) := by
  rintro ⟨op, h⟩
  have h1 := h 1 2 1 1 (by decide) (by decide)
  have h2 := h 2 4 1 1 (by decide) (by decide)
  have e : ((1 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) = ((2 : ℤ) : ℚ) / ((4 : ℤ) : ℚ) := by norm_num
  rw [e, h2] at h1
  norm_num at h1

/-- Step 2. The wrong sum lies strictly between the two numbers. -/
theorem between (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d) (h : (a : ℚ) / b < (c : ℚ) / d) :
    (a : ℚ) / b < ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) ∧
      ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) < (c : ℚ) / d := by
  have hb' : (0 : ℚ) < b := Int.cast_pos.2 hb
  have hd' : (0 : ℚ) < d := Int.cast_pos.2 hd
  have hbd : (0 : ℚ) < ((b + d : ℤ) : ℚ) := Int.cast_pos.2 (add_pos hb hd)
  rw [div_lt_div_iff₀ hb' hd'] at h
  rw [div_lt_div_iff₀ hb' hbd, div_lt_div_iff₀ hbd hd']
  push_cast
  constructor <;> linarith

/-- Step 3. With `(z - x)/(y - z) = v/u` and a common denominator `q` of `x` and `y`, the
fractions `x = uqx/uq` and `y = vqy/vq` give `z`. -/
theorem every_between (x z y : ℚ) (hxz : x < z) (hzy : z < y) :
    ∃ a b c d : ℤ, 0 < b ∧ 0 < d ∧ x = (a : ℚ) / b ∧ y = (c : ℚ) / d ∧
      ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) = z := by
  have ht : 0 < (z - x) / (y - z) := div_pos (sub_pos.2 hxz) (sub_pos.2 hzy)
  obtain ⟨v, u, hv, hu, e⟩ : ∃ v u : ℤ, 0 < v ∧ 0 < u ∧ (z - x) / (y - z) = (v : ℚ) / u :=
    ⟨_, _, Rat.num_pos.2 ht, Int.natCast_pos.2 (Rat.den_pos _), by
      exact_mod_cast (Rat.num_div_den _).symm⟩
  obtain ⟨q, X, Y, hq, hX, hY⟩ : ∃ q X Y : ℤ, 0 < q ∧ (X : ℚ) = q * x ∧ (Y : ℚ) = q * y := by
    refine ⟨x.den * y.den, x.num * y.den, y.num * x.den,
      mul_pos (Int.natCast_pos.2 x.den_pos) (Int.natCast_pos.2 y.den_pos), ?_, ?_⟩
    · push_cast
      linear_combination -(y.den : ℚ) * Rat.mul_den_eq_num x
    · push_cast
      linear_combination -(x.den : ℚ) * Rat.mul_den_eq_num y
  have hu' : (0 : ℚ) < u := Int.cast_pos.2 hu
  have hv' : (0 : ℚ) < v := Int.cast_pos.2 hv
  have hq' : (0 : ℚ) < q := Int.cast_pos.2 hq
  have e' : (u : ℚ) * x + v * y = (u + v) * z := by
    rw [div_eq_div_iff (sub_pos.2 hzy).ne' hu'.ne'] at e
    linear_combination -e
  refine ⟨u * X, u * q, v * Y, v * q, mul_pos hu hq, mul_pos hv hq, ?_, ?_, ?_⟩
  · push_cast
    rw [hX, eq_div_iff (mul_pos hu' hq').ne']
    ring
  · push_cast
    rw [hY, eq_div_iff (mul_pos hv' hq').ne']
    ring
  · push_cast
    rw [hX, hY, div_eq_iff (add_pos (mul_pos hu' hq') (mul_pos hv' hq')).ne']
    linear_combination (q : ℚ) * e'

/-- **x.set.numbers.wrong-sum.solution.** Parts (a), (b) and (c). -/
theorem wrong_sum_solution :
    -- (a)
    (¬ ∃ op : ℚ → ℚ → ℚ, ∀ a b c d : ℤ, 0 < b → 0 < d →
      op ((a : ℚ) / b) ((c : ℚ) / d) = ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ)) ∧
    -- (b)
    (∀ a b c d : ℤ, 0 < b → 0 < d → (a : ℚ) / b < (c : ℚ) / d →
      (a : ℚ) / b < ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) ∧
        ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) < (c : ℚ) / d) ∧
    -- (c)
    (∀ x z y : ℚ, x < z → z < y → ∃ a b c d : ℤ, 0 < b ∧ 0 < d ∧
      x = (a : ℚ) / b ∧ y = (c : ℚ) / d ∧ ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) = z) :=
  ⟨no_operation, between, every_between⟩

end Arche.Lessons.First.W1Numbers.Rationals

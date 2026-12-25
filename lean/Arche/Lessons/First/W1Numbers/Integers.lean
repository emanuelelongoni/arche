import Mathlib.Tactic

/-!
The integers as classes of pairs of natural numbers, with the sum, the product and the order of
the atom set.numbers.integers. Lean's own `ℤ` is not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Numbers.Integers

universe u

/-! ### The laws of set.numbers.rings -/

/-- The laws of a commutative ring, as listed in set.numbers.rings. -/
structure CommRingLaws (K : Type u) [Zero K] [One K] [Add K] [Mul K] : Prop where
  add_assoc : ∀ x y z : K, (x + y) + z = x + (y + z)
  add_comm : ∀ x y : K, x + y = y + x
  add_zero : ∀ x : K, x + 0 = x
  exists_neg : ∀ x : K, ∃ y, x + y = 0
  mul_assoc : ∀ x y z : K, (x * y) * z = x * (y * z)
  mul_comm : ∀ x y : K, x * y = y * x
  mul_one : ∀ x : K, x * 1 = x
  mul_add : ∀ x y z : K, x * (y + z) = x * y + x * z

/-- The laws of the order in an ordered ring, as listed in set.numbers.rings. -/
structure OrderLaws (K : Type u) [Zero K] [Add K] [Mul K] [LE K] : Prop where
  refl : ∀ x : K, x ≤ x
  antisymm : ∀ x y : K, x ≤ y → y ≤ x → x = y
  trans : ∀ x y z : K, x ≤ y → y ≤ z → x ≤ z
  total : ∀ x y : K, x ≤ y ∨ y ≤ x
  add_le : ∀ x y z : K, x ≤ y → x + z ≤ y + z
  mul_nonneg : ∀ x y : K, 0 ≤ x → 0 ≤ y → 0 ≤ x * y

/-! ### Pairs -/

/-- `(m,n) ∼ (m',n')` means `m + n' = m' + n`. -/
def Rel (x y : ℕ × ℕ) : Prop := x.1 + y.2 = y.1 + x.2

/-- The rule for sums on pairs. -/
def addP (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 + y.1, x.2 + y.2)

/-- The rule for products on pairs. -/
def mulP (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The rule for the order on pairs. -/
def LeP (x y : ℕ × ℕ) : Prop := x.1 + y.2 ≤ y.1 + x.2

/-- Step 1. The relation is an equivalence relation. -/
theorem rel_equivalence : Equivalence Rel where
  refl _ := rfl
  symm h := h.symm
  trans := by
    rintro ⟨m, n⟩ ⟨m', n'⟩ ⟨m'', n''⟩ (h : m + n' = m' + n) (h' : m' + n'' = m'' + n')
    show m + n'' = m'' + n
    refine Nat.add_right_cancel (m := m' + n') ?_
    calc m + n'' + (m' + n') = (m + n') + (m' + n'') := by ring
      _ = (m' + n) + (m'' + n') := by rw [h, h']
      _ = m'' + n + (m' + n') := by ring

/-- Step 2, sums, first pair. -/
theorem addP_left {x x' : ℕ × ℕ} (h : Rel x x') (y : ℕ × ℕ) : Rel (addP x y) (addP x' y) := by
  have h : x.1 + x'.2 = x'.1 + x.2 := h
  show x.1 + y.1 + (x'.2 + y.2) = x'.1 + y.1 + (x.2 + y.2)
  calc x.1 + y.1 + (x'.2 + y.2) = (x.1 + x'.2) + (y.1 + y.2) := by ring
    _ = (x'.1 + x.2) + (y.1 + y.2) := by rw [h]
    _ = _ := by ring

/-- Step 2, products, first pair: multiply by `p`, by `q` with the sides exchanged, and add. -/
theorem mulP_left {x x' : ℕ × ℕ} (h : Rel x x') (y : ℕ × ℕ) : Rel (mulP x y) (mulP x' y) := by
  obtain ⟨m, n⟩ := x
  obtain ⟨m', n'⟩ := x'
  obtain ⟨p, q⟩ := y
  have h : m + n' = m' + n := h
  show (m * p + n * q) + (m' * q + n' * p) = (m' * p + n' * q) + (m * q + n * p)
  calc (m * p + n * q) + (m' * q + n' * p) = (m + n') * p + (m' + n) * q := by ring
    _ = (m' + n) * p + (m + n') * q := by rw [h]
    _ = _ := by ring

theorem addP_comm (x y : ℕ × ℕ) : addP x y = addP y x := by
  simp only [addP, Nat.add_comm]

theorem mulP_comm (x y : ℕ × ℕ) : mulP x y = mulP y x := by
  ext <;> simp only [mulP] <;> ring

/-- Step 2. The sum does not depend on the pairs. -/
theorem addP_congr {x x' y y' : ℕ × ℕ} (h : Rel x x') (k : Rel y y') :
    Rel (addP x y) (addP x' y') := by
  refine rel_equivalence.trans (addP_left h y) ?_
  rw [addP_comm x' y, addP_comm x' y']
  exact addP_left k x'

/-- Step 2. The product does not depend on the pairs. -/
theorem mulP_congr {x x' y y' : ℕ × ℕ} (h : Rel x x') (k : Rel y y') :
    Rel (mulP x y) (mulP x' y') := by
  refine rel_equivalence.trans (mulP_left h y) ?_
  rw [mulP_comm x' y, mulP_comm x' y']
  exact mulP_left k x'

/-- Step 5. One direction of the independence of the order: add `n'` (or `q'`) and cancel. -/
theorem leP_of {x x' y y' : ℕ × ℕ} (h : Rel x x') (k : Rel y y') (l : LeP x y) : LeP x' y' := by
  simp only [Rel, LeP] at *
  have first : x'.1 + y.2 ≤ y.1 + x'.2 := by
    refine Nat.le_of_add_le_add_right (b := x.2) ?_
    calc x'.1 + y.2 + x.2 = (x.1 + y.2) + x'.2 := by rw [Nat.add_right_comm, ← h]; ring
      _ ≤ (y.1 + x.2) + x'.2 := Nat.add_le_add_right l _
      _ = _ := by ring
  refine Nat.le_of_add_le_add_right (b := y.2) ?_
  calc x'.1 + y'.2 + y.2 = (x'.1 + y.2) + y'.2 := by ring
    _ ≤ (y.1 + x'.2) + y'.2 := Nat.add_le_add_right first _
    _ = (y.1 + y'.2) + x'.2 := by ring
    _ = _ := by rw [k]; ring

/-- Step 5. The order does not depend on the pairs. -/
theorem leP_congr {x x' y y' : ℕ × ℕ} (h : Rel x x') (k : Rel y y') : LeP x y ↔ LeP x' y' :=
  ⟨leP_of h k, leP_of (rel_equivalence.symm h) (rel_equivalence.symm k)⟩

/-! ### The integers -/

instance pairs : Setoid (ℕ × ℕ) := ⟨Rel, rel_equivalence⟩

/-- An integer is a class of pairs. -/
def Z : Type := Quotient pairs

/-- `cls m n` is the class `[m,n]`. -/
def cls (m n : ℕ) : Z := Quotient.mk pairs (m, n)

theorem cls_eq_iff {m n m' n' : ℕ} : cls m n = cls m' n' ↔ m + n' = m' + n :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := pairs) h⟩

theorem exists_cls (x : Z) : ∃ m n, x = cls m n := by
  induction x using Quotient.inductionOn with
  | h p => exact ⟨p.1, p.2, rfl⟩

instance : Zero Z := ⟨cls 0 0⟩
instance : One Z := ⟨cls 1 0⟩
instance : Add Z := ⟨Quotient.map₂ addP fun _ _ h _ _ k => addP_congr h k⟩
instance : Mul Z := ⟨Quotient.map₂ mulP fun _ _ h _ _ k => mulP_congr h k⟩
instance : Neg Z := ⟨Quotient.map (fun x => (x.2, x.1)) fun x y (h : x.1 + y.2 = y.1 + x.2) =>
  show x.2 + y.1 = y.2 + x.1 by omega⟩
instance : LE Z := ⟨Quotient.lift₂ LeP fun _ _ _ _ h k => propext (leP_congr h k)⟩

theorem add_cls (m n p q : ℕ) : cls m n + cls p q = cls (m + p) (n + q) := rfl
theorem mul_cls (m n p q : ℕ) : cls m n * cls p q = cls (m * p + n * q) (m * q + n * p) := rfl
theorem neg_cls (m n : ℕ) : -cls m n = cls n m := rfl
theorem le_cls (m n p q : ℕ) : cls m n ≤ cls p q ↔ m + q ≤ p + n := Iff.rfl
theorem zero_def : (0 : Z) = cls 0 0 := rfl
theorem one_def : (1 : Z) = cls 1 0 := rfl

theorem add_neg_self (x : Z) : x + -x = 0 := by
  obtain ⟨m, n, rfl⟩ := exists_cls x
  rw [neg_cls, add_cls, zero_def, cls_eq_iff]
  ring

/-- Step 3. The integers are a commutative ring. -/
theorem ring_laws : CommRingLaws Z where
  add_assoc x y z := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    obtain ⟨p, q, rfl⟩ := exists_cls y
    obtain ⟨u, v, rfl⟩ := exists_cls z
    simp only [add_cls, Nat.add_assoc]
  add_comm x y := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    obtain ⟨p, q, rfl⟩ := exists_cls y
    rw [add_cls, add_cls, Nat.add_comm m, Nat.add_comm n]
  add_zero x := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    rfl
  exists_neg x := ⟨-x, add_neg_self x⟩
  mul_assoc x y z := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    obtain ⟨p, q, rfl⟩ := exists_cls y
    obtain ⟨u, v, rfl⟩ := exists_cls z
    simp only [mul_cls]
    congr 1 <;> ring
  mul_comm x y := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    obtain ⟨p, q, rfl⟩ := exists_cls y
    simp only [mul_cls]
    congr 1 <;> ring
  mul_one x := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    simp only [one_def, mul_cls]
    congr 1 <;> ring
  mul_add x y z := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    obtain ⟨p, q, rfl⟩ := exists_cls y
    obtain ⟨u, v, rfl⟩ := exists_cls z
    simp only [mul_cls, add_cls]
    congr 1 <;> ring

/-- Step 4. Every integer is `[k,0]` or `[0,k]`. -/
theorem normal_form (x : Z) : ∃ k, x = cls k 0 ∨ x = cls 0 k := by
  obtain ⟨m, n, rfl⟩ := exists_cls x
  rcases Nat.le_total n m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨k, Or.inl (cls_eq_iff.2 (by ring))⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨k, Or.inr (cls_eq_iff.2 (by ring))⟩

/-- Step 4. The number `k` is unique. -/
theorem normal_form_unique (x : Z) : ∃! k, x = cls k 0 ∨ x = cls 0 k := by
  obtain ⟨k, hk⟩ := normal_form x
  refine ⟨k, hk, fun l hl => ?_⟩
  rcases hk with rfl | rfl <;> rcases hl with h | h <;> have := cls_eq_iff.1 h <;> omega

/-- Step 5. An integer that is at least `0` is some `[k,0]`. -/
theorem eq_nat_of_nonneg {x : Z} (h : 0 ≤ x) : ∃ k, x = cls k 0 := by
  obtain ⟨m, n, rfl⟩ := exists_cls x
  have h : 0 + n ≤ m + 0 := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
  exact ⟨k, cls_eq_iff.2 (by ring)⟩

/-- Step 5. The order makes the integers an ordered ring. -/
theorem order_laws : OrderLaws Z where
  refl x := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    exact Nat.le_refl (m + n)
  antisymm x y := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    obtain ⟨p, q, rfl⟩ := exists_cls y
    exact fun h k => cls_eq_iff.2 (Nat.le_antisymm h k)
  trans x y z := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    obtain ⟨p, q, rfl⟩ := exists_cls y
    obtain ⟨u, v, rfl⟩ := exists_cls z
    intro (h : m + q ≤ p + n) (k : p + v ≤ u + q)
    show m + v ≤ u + n
    refine Nat.le_of_add_le_add_right (b := p + q) ?_
    calc m + v + (p + q) = (m + q) + (p + v) := by ring
      _ ≤ (p + n) + (u + q) := Nat.add_le_add h k
      _ = u + n + (p + q) := by ring
  total x y := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    obtain ⟨p, q, rfl⟩ := exists_cls y
    exact Nat.le_total (m + q) (p + n)
  add_le x y z := by
    obtain ⟨m, n, rfl⟩ := exists_cls x
    obtain ⟨p, q, rfl⟩ := exists_cls y
    obtain ⟨u, v, rfl⟩ := exists_cls z
    intro (h : m + q ≤ p + n)
    show m + u + (q + v) ≤ p + u + (n + v)
    calc m + u + (q + v) = (m + q) + (u + v) := by ring
      _ ≤ (p + n) + (u + v) := Nat.add_le_add_right h _
      _ = _ := by ring
  mul_nonneg x y hx hy := by
    obtain ⟨k, rfl⟩ := eq_nat_of_nonneg hx
    obtain ⟨l, rfl⟩ := eq_nat_of_nonneg hy
    show 0 + (k * 0 + 0 * l) ≤ k * l + 0 * 0 + 0
    simp

/-- Step 4. The rule for products of natural numbers. -/
theorem mul_nat (k l : ℕ) : cls k 0 * cls l 0 = cls (k * l) 0 := by
  simp [mul_cls]

/-- Step 6. A product vanishes only if a factor does. -/
theorem eq_zero_or (x y : Z) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  obtain ⟨k, hk⟩ := normal_form x
  obtain ⟨l, hl⟩ := normal_form y
  have kl : k * l = 0 := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;>
      simpa [mul_cls, zero_def, cls_eq_iff, eq_comm] using h
  rcases Nat.mul_eq_zero.1 kl with rfl | rfl
  · exact Or.inl (hk.elim id id)
  · exact Or.inr (hl.elim id id)

/-- **set.numbers.integers-work.proof.** All parts of set.numbers.integers-work for the set `Z` of
classes of pairs. -/
theorem integers_work :
    -- (a) the relation is an equivalence relation, and the rules do not depend on the pairs
    Equivalence Rel ∧
    (∀ x x' y y' : ℕ × ℕ, Rel x x' → Rel y y' →
      Rel (addP x y) (addP x' y') ∧ Rel (mulP x y) (mulP x' y') ∧ (LeP x y ↔ LeP x' y')) ∧
    -- the integers are the classes, with the sum, the product and the order of the rules
    (∀ x : Z, ∃ m n, x = cls m n) ∧
    (∀ m n m' n' : ℕ, cls m n = cls m' n' ↔ m + n' = m' + n) ∧
    (∀ m n p q : ℕ, cls m n + cls p q = cls (m + p) (n + q) ∧
      cls m n * cls p q = cls (m * p + n * q) (m * q + n * p) ∧
      (cls m n ≤ cls p q ↔ m + q ≤ p + n)) ∧
    -- (b) an ordered commutative ring with the named elements and without zero divisors
    CommRingLaws Z ∧ OrderLaws Z ∧
    (0 : Z) = cls 0 0 ∧ (1 : Z) = cls 1 0 ∧
    (∀ x : Z, x + -x = 0) ∧ (∀ m n : ℕ, -cls m n = cls n m) ∧
    (∀ x y : Z, x * y = 0 → x = 0 ∨ y = 0) ∧
    -- (c) the natural numbers in the integers
    Function.Injective (fun n : ℕ => cls n 0) ∧
    (∀ k l : ℕ, cls (k + l) 0 = cls k 0 + cls l 0 ∧ cls (k * l) 0 = cls k 0 * cls l 0 ∧
      (cls k 0 ≤ cls l 0 ↔ k ≤ l)) ∧
    (∀ x : Z, ∃! n : ℕ, x = cls n 0 ∨ x = -cls n 0) :=
  ⟨rel_equivalence, fun _ _ _ _ h k => ⟨addP_congr h k, mulP_congr h k, leP_congr h k⟩,
    exists_cls, fun _ _ _ _ => cls_eq_iff, fun _ _ _ _ => ⟨rfl, rfl, Iff.rfl⟩,
    ring_laws, order_laws, rfl, rfl, add_neg_self, neg_cls, eq_zero_or,
    fun _ _ h => cls_eq_iff.1 h, fun k l => ⟨rfl, (mul_nat k l).symm, Iff.rfl⟩,
    normal_form_unique⟩

end Arche.Lessons.First.W1Numbers.Integers

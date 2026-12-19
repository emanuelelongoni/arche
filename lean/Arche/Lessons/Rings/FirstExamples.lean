import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NormNum
import Arche.Lessons.Rings.ZeroDivisors

/-! The rings of real functions and of real matrices, an element without inverse in each, and the
absence of zero divisors in a field. The ring and field laws are written out below and checked one
by one. No ring instance on functions or matrices is used to obtain them. -/

set_option autoImplicit false

namespace Arche.Lessons.Rings.FirstExamples

open Finset

/-- The laws of `ring.divisors.ring`: an abelian group under addition, an associative
multiplication with a two-sided identity, and both distributive laws. -/
structure RingLaws (R : Type*) [Add R] [Zero R] [Neg R] [Mul R] [One R] : Prop where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  add_zero : ∀ a : R, a + 0 = a
  add_neg : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (b + c) * a = b * a + c * a

/-- The laws of `ring.witt.field`: a commutative ring with `0 ≠ 1` and an inverse for each
nonzero element. -/
structure FieldLaws (K : Type*) [Add K] [Zero K] [Neg K] [Mul K] [One K] : Prop
    extends RingLaws K where
  mul_comm : ∀ a b : K, a * b = b * a
  zero_ne_one : (0 : K) ≠ 1
  inverse : ∀ a : K, a ≠ 0 → ∃ b : K, a * b = 1 ∧ b * a = 1

/-- The function `x ↦ x`. -/
def iota : ℝ → ℝ := fun x => x

/-- `ring.divisors.functions.proof`. The first clause records that the operations are the
pointwise ones. -/
theorem functions :
    (∀ (f g : ℝ → ℝ) (x : ℝ), (f + g) x = f x + g x ∧ (f * g) x = f x * g x ∧
      (-f) x = -f x ∧ (0 : ℝ → ℝ) x = 0 ∧ (1 : ℝ → ℝ) x = 1) ∧
    RingLaws (ℝ → ℝ) ∧ (∀ f g : ℝ → ℝ, f * g = g * f) ∧
    ¬ (∀ f : ℝ → ℝ, iota * f = f ∧ f * iota = f) ∧
    (∀ f : ℝ → ℝ, f ∘ iota = f ∧ iota ∘ f = f) := by
  -- Step 1: the laws of addition, at one point x.
  have assoc (f g h : ℝ → ℝ) : (f + g) + h = f + (g + h) :=
    funext fun x => _root_.add_assoc (f x) (g x) (h x)
  have comm (f g : ℝ → ℝ) : f + g = g + f := funext fun x => _root_.add_comm (f x) (g x)
  have zero (f : ℝ → ℝ) : f + 0 = f := funext fun x => _root_.add_zero (f x)
  have neg (f : ℝ → ℝ) : f + -f = 0 := funext fun x => add_neg_cancel (f x)
  -- Step 2: the laws of multiplication.
  have mulAssoc (f g h : ℝ → ℝ) : (f * g) * h = f * (g * h) :=
    funext fun x => _root_.mul_assoc (f x) (g x) (h x)
  have mulComm (f g : ℝ → ℝ) : f * g = g * f := funext fun x => _root_.mul_comm (f x) (g x)
  have oneMul (f : ℝ → ℝ) : 1 * f = f := funext fun x => _root_.one_mul (f x)
  have mulOne (f : ℝ → ℝ) : f * 1 = f := (mulComm f 1).trans (oneMul f)
  -- Step 3: distributivity on the left at x, and on the right by commutativity.
  have left (f g h : ℝ → ℝ) : f * (g + h) = f * g + f * h :=
    funext fun x => mul_add (f x) (g x) (h x)
  have right (f g h : ℝ → ℝ) : (g + h) * f = g * f + h * f := by
    rw [mulComm (g + h) f, left, mulComm f g, mulComm f h]
  -- Step 4: ι times the constant 1 has the value 2 at 2.
  have notIdentity : ¬ (∀ f : ℝ → ℝ, iota * f = f ∧ f * iota = f) := by
    intro h
    have value : (2 : ℝ) * 1 = 1 := congrFun (h 1).1 2
    norm_num at value
  exact ⟨fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
    ⟨assoc, comm, zero, neg, mulAssoc, oneMul, mulOne, left, right⟩, mulComm, notIdentity,
    fun _ => ⟨rfl, rfl⟩⟩

/-- The argument for matrices over any ring. Commutativity of the entries is not used. -/
theorem matrixLaws (R : Type*) [Ring R] (n : ℕ) : RingLaws (Matrix (Fin n) (Fin n) R) := by
  -- Step 1: addition, in each position.
  have assoc (A B C : Matrix (Fin n) (Fin n) R) : (A + B) + C = A + (B + C) :=
    funext fun i => funext fun j => _root_.add_assoc (A i j) (B i j) (C i j)
  have comm (A B : Matrix (Fin n) (Fin n) R) : A + B = B + A :=
    funext fun i => funext fun j => _root_.add_comm (A i j) (B i j)
  have zero (A : Matrix (Fin n) (Fin n) R) : A + 0 = A :=
    funext fun i => funext fun j => _root_.add_zero (A i j)
  have neg (A : Matrix (Fin n) (Fin n) R) : A + -A = 0 :=
    funext fun i => funext fun j => add_neg_cancel (A i j)
  -- Step 2: exchange the two finite sums.
  have mulAssoc (A B C : Matrix (Fin n) (Fin n) R) : (A * B) * C = A * (B * C) := by
    funext i j
    calc ((A * B) * C) i j = ∑ l, (∑ k, A i k * B k l) * C l j := rfl
      _ = ∑ l, ∑ k, A i k * B k l * C l j := sum_congr rfl fun l _ => sum_mul _ _ _
      _ = ∑ k, ∑ l, A i k * B k l * C l j := sum_comm
      _ = ∑ k, A i k * ∑ l, B k l * C l j := sum_congr rfl fun k _ => by
          rw [mul_sum]
          exact sum_congr rfl fun l _ => _root_.mul_assoc _ _ _
      _ = (A * (B * C)) i j := rfl
  -- Step 3: only one term of each sum can be nonzero.
  have oneMul (A : Matrix (Fin n) (Fin n) R) : 1 * A = A := by
    funext i j
    calc ((1 : Matrix (Fin n) (Fin n) R) * A) i j =
          ∑ k, (1 : Matrix (Fin n) (Fin n) R) i k * A k j := rfl
      _ = (1 : Matrix (Fin n) (Fin n) R) i i * A i j :=
          sum_eq_single i (fun k _ ne => by rw [Matrix.one_apply_ne ne.symm, zero_mul])
            (fun h => absurd (mem_univ i) h)
      _ = A i j := by rw [Matrix.one_apply_eq, _root_.one_mul]
  have mulOne (A : Matrix (Fin n) (Fin n) R) : A * 1 = A := by
    funext i j
    calc (A * (1 : Matrix (Fin n) (Fin n) R)) i j =
          ∑ k, A i k * (1 : Matrix (Fin n) (Fin n) R) k j := rfl
      _ = A i j * (1 : Matrix (Fin n) (Fin n) R) j j :=
          sum_eq_single j (fun k _ ne => by rw [Matrix.one_apply_ne ne, mul_zero])
            (fun h => absurd (mem_univ j) h)
      _ = A i j := by rw [Matrix.one_apply_eq, _root_.mul_one]
  -- Step 4: both distributive laws, in each position.
  have left (A B C : Matrix (Fin n) (Fin n) R) : A * (B + C) = A * B + A * C := by
    funext i j
    calc (A * (B + C)) i j = ∑ k, A i k * (B k j + C k j) := rfl
      _ = ∑ k, (A i k * B k j + A i k * C k j) := sum_congr rfl fun k _ => mul_add _ _ _
      _ = (∑ k, A i k * B k j) + ∑ k, A i k * C k j := sum_add_distrib
      _ = (A * B + A * C) i j := rfl
  have right (A B C : Matrix (Fin n) (Fin n) R) : (B + C) * A = B * A + C * A := by
    funext i j
    calc ((B + C) * A) i j = ∑ k, (B i k + C i k) * A k j := rfl
      _ = ∑ k, (B i k * A k j + C i k * A k j) := sum_congr rfl fun k _ => add_mul _ _ _
      _ = (∑ k, B i k * A k j) + ∑ k, C i k * A k j := sum_add_distrib
      _ = (B * A + C * A) i j := rfl
  exact ⟨assoc, comm, zero, neg, mulAssoc, oneMul, mulOne, left, right⟩

/-- `ring.divisors.matrices.proof`. The first clause records the operations of the statement. -/
theorem matrices (n : ℕ) (_size : 1 ≤ n) :
    (∀ (A B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      (A + B) i j = A i j + B i j ∧ (A * B) i j = ∑ k, A i k * B k j ∧ (-A) i j = -A i j ∧
      (0 : Matrix (Fin n) (Fin n) ℝ) i j = 0 ∧
      (1 : Matrix (Fin n) (Fin n) ℝ) i j = if i = j then 1 else 0) ∧
    RingLaws (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, Matrix.one_apply⟩, matrixLaws ℝ n⟩

/-- The matrix with entry 1 in the first row and first column, and 0 elsewhere. -/
def corner (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0

/-- Part 1 of `ring.divisors.not-fields`: every product with ι vanishes at 0. -/
theorem functionsNotField :
    iota ≠ 0 ∧ (∀ g : ℝ → ℝ, iota * g ≠ 1 ∧ g * iota ≠ 1) ∧ ¬ FieldLaws (ℝ → ℝ) := by
  have nonzero : iota ≠ 0 := fun h => one_ne_zero (α := ℝ) (congrFun h 1)
  have never (g : ℝ → ℝ) : iota * g ≠ 1 := by
    intro h
    have value : (0 : ℝ) * g 0 = 1 := congrFun h 0
    exact zero_ne_one ((zero_mul (g 0)).symm.trans value)
  refine ⟨nonzero, fun g => ⟨never g, fun h => never g ((functions.2.2.1 iota g).trans h)⟩, ?_⟩
  intro laws
  obtain ⟨g, hg, _⟩ := laws.inverse iota nonzero
  exact never g hg

/-- Part 2: for `n ≥ 2` every product with the corner matrix has entry 0 in position `(2, 2)`. -/
theorem matricesNotField (n : ℕ) (size : 2 ≤ n) :
    corner n ≠ 0 ∧ (¬ ∃ B : Matrix (Fin n) (Fin n) ℝ, corner n * B = 1) ∧
      (¬ ∃ B : Matrix (Fin n) (Fin n) ℝ, B * corner n = 1) ∧
    ¬ FieldLaws (Matrix (Fin n) (Fin n) ℝ) := by
  let first : Fin n := ⟨0, by omega⟩
  let second : Fin n := ⟨1, by omega⟩
  have nonzero : corner n ≠ 0 := by
    intro h
    have value : corner n first first = 0 := congrFun (congrFun h first) first
    simp [corner, first] at value
  have identity : (1 : Matrix (Fin n) (Fin n) ℝ) second second = 1 := Matrix.one_apply_eq _
  have row (k : Fin n) : corner n second k = 0 := by simp [corner, second]
  have column (k : Fin n) : corner n k second = 0 := by simp [corner, second]
  have noRight : ¬ ∃ B : Matrix (Fin n) (Fin n) ℝ, corner n * B = 1 := by
    rintro ⟨B, h⟩
    have value : (corner n * B) second second = 0 := by
      calc (corner n * B) second second = ∑ k, corner n second k * B k second := rfl
        _ = 0 := sum_eq_zero fun k _ => by rw [row, zero_mul]
    rw [h, identity] at value
    exact one_ne_zero value
  have noLeft : ¬ ∃ B : Matrix (Fin n) (Fin n) ℝ, B * corner n = 1 := by
    rintro ⟨B, h⟩
    have value : (B * corner n) second second = 0 := by
      calc (B * corner n) second second = ∑ k, B second k * corner n k second := rfl
        _ = 0 := sum_eq_zero fun k _ => by rw [column, mul_zero]
    rw [h, identity] at value
    exact one_ne_zero value
  refine ⟨nonzero, noRight, noLeft, fun laws => ?_⟩
  obtain ⟨B, hB, _⟩ := laws.inverse _ nonzero
  exact noRight ⟨B, hB⟩

/-- Part 3: the map `a ↦ (a)`, with the entry map as its inverse. -/
def sizeOne : ℝ ≃+* Matrix (Fin 1) (Fin 1) ℝ where
  toFun a := fun _ _ => a
  invFun A := A 0 0
  left_inv _ := rfl
  right_inv A := by
    funext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  map_add' _ _ := rfl
  map_mul' a b := by
    funext i j
    -- The sum that defines the product has a single term.
    exact (Fin.sum_univ_one fun _ : Fin 1 => a * b).symm

theorem sizeOneField : FieldLaws (Matrix (Fin 1) (Fin 1) ℝ) := by
  have one : sizeOne 1 = 1 := by
    funext i j
    rw [Subsingleton.elim i j]
    exact (Matrix.one_apply_eq j).symm
  have zero : sizeOne 0 = 0 := rfl
  refine { matrixLaws ℝ 1 with mul_comm := ?_, zero_ne_one := ?_, inverse := ?_ }
  · intro A B
    obtain ⟨a, rfl⟩ := sizeOne.surjective A
    obtain ⟨b, rfl⟩ := sizeOne.surjective B
    rw [← map_mul, ← map_mul, mul_comm]
  · intro h
    exact zero_ne_one (sizeOne.injective (zero.trans (h.trans one.symm)))
  · intro A hA
    obtain ⟨a, rfl⟩ := sizeOne.surjective A
    have ha : a ≠ 0 := fun h => hA (by rw [h, zero])
    refine ⟨sizeOne a⁻¹, ?_, ?_⟩
    · exact (sizeOne.map_mul' a a⁻¹).symm.trans ((congrArg sizeOne (mul_inv_cancel₀ ha)).trans one)
    · exact (sizeOne.map_mul' a⁻¹ a).symm.trans ((congrArg sizeOne (inv_mul_cancel₀ ha)).trans one)

/-- `ring.divisors.not-fields.proof`, all three parts, with the remark that the corner matrix of
size one is the identity. -/
theorem notFields :
    (iota ≠ 0 ∧ (∀ g : ℝ → ℝ, iota * g ≠ 1 ∧ g * iota ≠ 1) ∧ ¬ FieldLaws (ℝ → ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n → corner n ≠ 0 ∧ (¬ ∃ B : Matrix (Fin n) (Fin n) ℝ, corner n * B = 1) ∧
      (¬ ∃ B : Matrix (Fin n) (Fin n) ℝ, B * corner n = 1) ∧
      ¬ FieldLaws (Matrix (Fin n) (Fin n) ℝ)) ∧
    (∃ φ : ℝ ≃+* Matrix (Fin 1) (Fin 1) ℝ, (∀ a i j, φ a i j = a) ∧ (∀ A, φ.symm A = A 0 0) ∧
      φ 1 = 1) ∧
    FieldLaws (Matrix (Fin 1) (Fin 1) ℝ) ∧ corner 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have one : sizeOne 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    funext i j
    rw [Subsingleton.elim i j]
    exact (Matrix.one_apply_eq (α := ℝ) j).symm
  refine ⟨functionsNotField, matricesNotField,
    ⟨sizeOne, fun _ _ _ => rfl, fun _ => rfl, one⟩, sizeOneField, ?_⟩
  refine Eq.trans ?_ one
  funext i j
  exact ite_eq_left ⟨Fin.val_eq_zero i, Fin.val_eq_zero j⟩

/-- Step 1 of `ring.divisors.field.proof`. Commutativity is not used. -/
theorem cancel {F : Type*} [DivisionRing F] (a b : F) (zero : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases hb : b = 0
  · exact Or.inr hb
  · left
    calc a = a * 1 := (mul_one a).symm
      _ = a * (b * b⁻¹) := by rw [mul_inv_cancel₀ hb]
      _ = (a * b) * b⁻¹ := (mul_assoc a b b⁻¹).symm
      _ = 0 * b⁻¹ := by rw [zero]
      _ = 0 := zero_mul _

/-- `ring.divisors.field.proof`. The last three clauses are the conditions on an integral domain
in `ring.forced.domain`. -/
theorem field (F : Type*) [Field F] :
    (∀ a b : F, a * b = 0 → a = 0 ∨ b = 0) ∧
    (∀ a : F, ¬ ZeroDivisors.romanLeft a ∧ ¬ ZeroDivisors.romanRight a) ∧
    (∀ a b : F, a * b = b * a) ∧ (1 : F) ≠ 0 ∧ (∀ a b : F, a ≠ 0 → b ≠ 0 → a * b ≠ 0) := by
  have step (a b : F) (h : a * b = 0) : a = 0 ∨ b = 0 := cancel a b h
  have left (a : F) : ¬ ZeroDivisors.romanLeft a := by
    rintro ⟨ha, x, hx, h⟩
    exact (step a x h).elim ha hx
  have right (a : F) : ¬ ZeroDivisors.romanRight a := by
    rintro ⟨ha, x, hx, h⟩
    exact (step x a h).elim hx ha
  exact ⟨step, fun a => ⟨left a, right a⟩, mul_comm, one_ne_zero,
    fun a b ha hb h => (step a b h).elim ha hb⟩

end Arche.Lessons.Rings.FirstExamples

import Arche.Developments.NineAtMost.Claim6
import Arche.Lessons.Next.N1Cancel.FiniteRings
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.NineAtMost

/-!
Certificates for the drills of
`library/drills/dev.ring.cancel.few-divisors.nine-at-most.yaml`.

The clock with `n` hours is `ZMod n`, a bit is an element of `ZMod 2`, and pairs are added and
multiplied place by place. `Set.ncard` counts the elements of a finite set.
-/

open Arche.Lessons.Next.N1Cancel.FiniteRings

/-- A zero divisor, as the drills define it: `a ≠ 0`, and `a b = 0` or `b a = 0` for some `b ≠ 0`. -/
def IsZeroDivisor {R : Type*} [Ring R] (a : R) : Prop :=
  a ≠ 0 ∧ ∃ b, b ≠ 0 ∧ (a * b = 0 ∨ b * a = 0)

instance {R : Type*} [Ring R] [Fintype R] [DecidableEq R] (a : R) :
    Decidable (IsZeroDivisor a) := by
  unfold IsZeroDivisor
  infer_instance

/-- A zero divisor is a left or a right zero divisor. -/
theorem isZeroDivisor_iff {R : Type*} [Ring R] (a : R) :
    IsZeroDivisor a ↔ IsLeftZeroDivisor a ∨ IsRightZeroDivisor a := by
  constructor
  · rintro ⟨ha, b, hb, h | h⟩
    · exact Or.inl ⟨ha, b, hb, h⟩
    · exact Or.inr ⟨ha, b, hb, h⟩
  · rintro (⟨ha, b, hb, h⟩ | ⟨ha, b, hb, h⟩)
    · exact ⟨ha, b, hb, Or.inl h⟩
    · exact ⟨ha, b, hb, Or.inr h⟩

/-- A unit is not a zero divisor. -/
theorem unit_not {R : Type*} [Ring R] {a : R} (ha : IsUnit a) : ¬ IsZeroDivisor a := by
  rw [isZeroDivisor_iff]
  exact fun h => h.elim (unit_not_left ha) (unit_not_right ha)

/-- To count the elements with a property in a finite type, count them in the list of all. -/
theorem ncard_eq {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-! ### Many or few -/

/-- `same-product`: on the clock with `12` hours `y ↦ 8 y` has the three values `0, 4, 8`; `0` is taken
for `y = 0, 3, 6, 9`, `4` for `y = 2, 5, 8, 11`, and `6` never. Each value that occurs is taken four
times. -/
theorem same_product :
    (Set.range fun y : ZMod 12 => 8 * y).ncard = 3 ∧
    {y : ZMod 12 | 8 * y = 0}.ncard = 4 ∧
    {y : ZMod 12 | 8 * y = 4}.ncard = 4 ∧
    {y : ZMod 12 | 8 * y = 6}.ncard = 0 ∧
    (∀ v : ZMod 12, (∃ y, 8 * y = v) ↔ v = 0 ∨ v = 8 ∨ v = 4) ∧
    (∀ y : ZMod 12, 8 * y = 0 ↔ y = 0 ∨ y = 3 ∨ y = 6 ∨ y = 9) ∧
    (∀ y : ZMod 12, 8 * y = 4 ↔ y = 2 ∨ y = 5 ∨ y = 8 ∨ y = 11) ∧
    (∀ z : ZMod 12, {y : ZMod 12 | 8 * y = 8 * z}.ncard = 4) := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, fun z => ?_⟩
  · rw [show (Set.range fun y : ZMod 12 => 8 * y) = {v | ∃ y, 8 * y = v} from rfl, ncard_eq]
    decide
  · rw [ncard_eq]; decide
  · rw [ncard_eq]; decide
  · rw [ncard_eq]; decide
  · rw [ncard_eq]
    revert z
    decide

/-- `infinite-rings`: the second and the fourth statement hold for every infinite ring, commutative or
not. The first and the third fail for the pairs of an integer and a bit: this ring is infinite, it has
zero divisors, and `(0, 1)` has only the two multiples `(0, 0)` and `(0, 1)`. The reason in the
explanation: if `a b = 0` with `a, b ≠ 0`, then all `y a` and all `y` with `y a = 0` are zero divisors
or `0`, and in every ring, if both sets are finite, the ring is finite. -/
theorem infinite_rings :
    -- the second statement
    (∀ (R : Type*) [Ring R] [Infinite R], (∃ a : R, IsZeroDivisor a) →
      {a : R | IsZeroDivisor a}.Infinite) ∧
    -- the fourth statement
    (∀ (R : Type*) [Ring R] [Infinite R] (a : R),
      (Set.range fun y : R => y * a).Infinite ∨ {y : R | y * a = 0}.Infinite) ∧
    -- the first and the third fail
    (Infinite (ℤ × ZMod 2) ∧ (∃ a : ℤ × ZMod 2, IsZeroDivisor a) ∧
      ((0, 1) : ℤ × ZMod 2) ≠ 0 ∧
      (Set.range fun y : ℤ × ZMod 2 => y * (0, 1)) = {(0, 0), (0, 1)} ∧
      ¬ (Set.range fun y : ℤ × ZMod 2 => y * (0, 1)).Infinite) ∧
    -- the reason
    (∀ (R : Type*) [Ring R] (a b : R), a ≠ 0 → b ≠ 0 → a * b = 0 →
      ∀ y : R, (y * a = 0 ∨ IsZeroDivisor (y * a)) ∧ (y * a = 0 → y = 0 ∨ IsZeroDivisor y)) := by
  have two : (Set.range fun y : ℤ × ZMod 2 => y * (0, 1)) = {(0, 0), (0, 1)} := by
    have bit : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨k, r⟩, rfl⟩
      rcases bit r with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, zero_mul _⟩
      · exact ⟨1, by simp⟩
  refine ⟨fun R _ _ ⟨a, ha⟩ => ?_, fun R _ _ a => ?_,
    ⟨inferInstance, ⟨(0, 1), by decide, (1, 0), by decide, Or.inl (by decide)⟩, by decide, two, ?_⟩,
    fun R _ a b ha hb hab y => ⟨?_, fun hy => ?_⟩⟩
  · obtain ⟨hl, hr⟩ := few_divisors.2.1 R
    rcases (isZeroDivisor_iff a).mp ha with h | h
    · exact (hl.resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨a, h⟩)).mono
        fun x hx => (isZeroDivisor_iff x).mpr (Or.inl hx)
    · exact (hr.resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨a, h⟩)).mono
        fun x hx => (isZeroDivisor_iff x).mpr (Or.inr hx)
  · by_contra h
    rw [not_or, Set.not_infinite, Set.not_infinite] at h
    obtain ⟨hI, hK⟩ := h
    apply not_finite_iff_infinite.mpr ‹Infinite R›
    let f : R →+ R := AddMonoidHom.mulRight a
    have hker : Nat.card f.ker = {y : R | y * a = 0}.ncard := rfl
    have hran : Nat.card f.range = (Set.range fun y : R => y * a).ncard := rfl
    refine Nat.finite_of_card_ne_zero ?_
    rw [← AddSubgroup.card_mul_index f.ker, AddSubgroup.index_ker, hker, hran]
    exact mul_ne_zero (Set.ncard_ne_zero_of_mem (a := 0) (zero_mul a) hK)
      (Set.ncard_ne_zero_of_mem ⟨0, rfl⟩ hI)
  · rw [two, Set.not_infinite]
    exact Set.toFinite _
  · by_cases h : y * a = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, b, hb, Or.inl (by rw [mul_assoc, hab, mul_zero])⟩
  · by_cases h : y = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, a, ha, Or.inl hy⟩

/-- `bound-and-truth`: with `25` hours there are the four zero divisors `5, 10, 15, 20`, and the bound
`25` is the size; with `8` hours there are the three zero divisors `2, 4, 6`, and the bound `16` is
twice the size. The bound itself: a ring with exactly `n ≥ 1` left zero divisors, or exactly `n ≥ 1`
right zero divisors, is finite with at most `(n + 1)²` elements. -/
theorem bound_and_truth :
    ({a : ZMod 25 | IsZeroDivisor a}.ncard = 4 ∧
      ({a : ZMod 25 | IsZeroDivisor a}.ncard + 1) ^ 2 = 25 ∧ Nat.card (ZMod 25) = 25) ∧
    ({a : ZMod 8 | IsZeroDivisor a}.ncard = 3 ∧
      ({a : ZMod 8 | IsZeroDivisor a}.ncard + 1) ^ 2 = 16 ∧ 16 = 2 * Nat.card (ZMod 8)) ∧
    (∀ a : ZMod 25, IsZeroDivisor a ↔ a = 5 ∨ a = 10 ∨ a = 15 ∨ a = 20) ∧
    (∀ a : ZMod 8, IsZeroDivisor a ↔ a = 2 ∨ a = 4 ∨ a = 6) ∧
    (∀ (R : Type*) [Ring R] (n : ℕ), 1 ≤ n →
      ({a : R | IsLeftZeroDivisor a}.ncard = n ∨ {a : R | IsRightZeroDivisor a}.ncard = n) →
        Finite R ∧ Nat.card R ≤ (n + 1) ^ 2) := by
  have h25 : {a : ZMod 25 | IsZeroDivisor a}.ncard = 4 := by
    rw [ncard_eq]; decide +kernel
  have h8 : {a : ZMod 8 | IsZeroDivisor a}.ncard = 3 := by
    rw [ncard_eq]; decide +kernel
  refine ⟨⟨h25, by rw [h25]; rfl, Nat.card_zmod 25⟩, ⟨h8, by rw [h8]; rfl, by rw [Nat.card_zmod]⟩,
    by decide +kernel, by decide +kernel,
    fun R _ n hn h => h.elim (few_divisors.1 R n hn).1 (few_divisors.1 R n hn).2⟩

/-! ### Unit or zero divisor? -/

/-- `thirty-hours`: with `30` hours there are `8` units and `21` zero divisors, and with `13` hours
`12` units and no zero divisor. The units with `30` hours are written out; they are the hours whose
greatest common divisor with `30` is `1`. Every other hour except `0` is a zero divisor. -/
theorem thirty_hours :
    {a : ZMod 30 | IsUnit a}.ncard = 8 ∧ {a : ZMod 30 | IsZeroDivisor a}.ncard = 21 ∧
    {a : ZMod 13 | IsUnit a}.ncard = 12 ∧ {a : ZMod 13 | IsZeroDivisor a}.ncard = 0 ∧
    (∀ a : ZMod 30, IsUnit a ↔ a = 1 ∨ a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 17 ∨ a = 19 ∨ a = 23 ∨ a = 29) ∧
    (∀ a : ZMod 30, IsUnit a ↔ a.val.gcd 30 = 1) ∧
    (∀ a : ZMod 30, IsZeroDivisor a ↔ a ≠ 0 ∧ ¬ IsUnit a) ∧
    (∀ a : ZMod 13, IsUnit a ↔ a ≠ 0) := by
  simp only [isUnit_iff_exists_inv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ncard_eq]; decide +kernel
  · rw [ncard_eq]; decide +kernel
  · rw [ncard_eq]; decide +kernel
  · rw [ncard_eq]; decide +kernel
  all_goals decide +kernel

/-- `powers-come-back`: in every finite commutative ring with `1 ≠ 0` the first, the second and the
fourth statement hold. The third and the fifth fail for `2` on the clock with `6` hours, which is
neither `0` nor a unit, and whose powers from the first on are `2, 4, 2, 4, …`. The reason in the
explanation: two powers of `a` are equal, and if `a ^ m = a ^ n` with `m < n` and `a` can be
cancelled, then `a ^ (n - m) = 1`, and `a ^ (n - m - 1)` is an inverse of `a`. -/
theorem powers_come_back :
    (∀ (R : Type*) [CommRing R] [Finite R] [Nontrivial R] (a : R),
      -- the first, the second and the fourth statement
      (IsUnit a → ∃ n : ℕ, 1 ≤ n ∧ a ^ n = 1) ∧
      ((∀ x y : R, a * x = a * y → x = y) → IsUnit a) ∧
      (IsUnit a → ∃ k : ℕ, a * a ^ k = 1 ∧ a ^ k * a = 1) ∧
      -- the reason
      (∃ m n : ℕ, m < n ∧ a ^ m = a ^ n) ∧
      (∀ m n : ℕ, m < n → a ^ m = a ^ n → (∀ x y : R, a * x = a * y → x = y) →
        a ^ (n - m) = 1 ∧ a * a ^ (n - m - 1) = 1)) ∧
    -- the third and the fifth fail
    ((2 : ZMod 6) ≠ 0 ∧ ¬ IsUnit (2 : ZMod 6) ∧
      (∀ n : ℕ, 1 ≤ n → (2 : ZMod 6) ^ n ≠ 1 ∧ (2 : ZMod 6) ^ n ≠ 0) ∧
      ∀ k : ℕ, (2 : ZMod 6) ^ (2 * k + 1) = 2 ∧ (2 : ZMod 6) ^ (2 * k + 2) = 4) := by
  have six : ∀ k : ℕ, (2 : ZMod 6) ^ (2 * k + 1) = 2 ∧ (2 : ZMod 6) ^ (2 * k + 2) = 4 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have e1 : (2 : ZMod 6) ^ (2 * (k + 1) + 1) = 2 ^ (2 * k + 2) * 2 := pow_succ _ _
      have e2 : (2 : ZMod 6) ^ (2 * (k + 1) + 1) = 2 := by rw [e1, ih.2]; decide
      have e3 : (2 : ZMod 6) ^ (2 * (k + 1) + 2) = 2 ^ (2 * (k + 1) + 1) * 2 := pow_succ _ _
      exact ⟨e2, by rw [e3, e2]; decide⟩
  refine ⟨fun R _ _ _ a => ?_, by decide, ?_, fun n hn => ?_, six⟩
  · have rep : ∃ m n : ℕ, m < n ∧ a ^ m = a ^ n := by
      obtain ⟨m, n, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => a ^ n
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨m, n, hlt, h⟩
      · exact ⟨n, m, hlt, h.symm⟩
    have cancel : ∀ m n : ℕ, m < n → a ^ m = a ^ n → (∀ x y : R, a * x = a * y → x = y) →
        a ^ (n - m) = 1 ∧ a * a ^ (n - m - 1) = 1 := by
      intro m n hmn h hc
      have pw : ∀ (j : ℕ) (x y : R), a ^ j * x = a ^ j * y → x = y := by
        intro j
        induction j with
        | zero => intro x y h; simpa using h
        | succ j ih =>
          intro x y h
          rw [pow_succ, mul_assoc, mul_assoc] at h
          exact hc _ _ (ih _ _ h)
      have h1 : a ^ (n - m) = 1 := by
        apply pw m
        rw [← pow_add, mul_one, Nat.add_sub_cancel' hmn.le, h]
      refine ⟨h1, ?_⟩
      rw [← pow_succ', Nat.sub_add_cancel (by omega), h1]
    have ofUnit : IsUnit a → ∀ x y : R, a * x = a * y → x = y :=
      fun hu x y h => hu.mul_left_cancel h
    obtain ⟨m, n, hmn, h⟩ := rep
    refine ⟨fun hu => ⟨n - m, by omega, (cancel m n hmn h (ofUnit hu)).1⟩,
      fun hc => IsUnit.of_mul_eq_one _ (cancel m n hmn h hc).2, fun hu => ?_, ⟨m, n, hmn, h⟩, cancel⟩
    have h1 := (cancel m n hmn h (ofUnit hu)).2
    exact ⟨n - m - 1, h1, by rw [mul_comm, h1]⟩
  · rw [isUnit_iff_exists_inv]
    decide
  · obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩
    · rw [hk, (six k).1]; decide
    · rw [hk, (six k).2]; decide

/-- The ring of the `2 × 2` matrices of bits. -/
abbrev BitMatrix : Type := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- `matrices-of-bits`: the second, the fourth and the fifth matrix are zero divisors, and the first and
the third are units and not zero divisors. The ring has `16` elements, each matrix other than `0` is a
unit or a zero divisor, the units are the matrices with determinant `1`, the five determinants are
`1, 0, 1, 0, 0`, and the second matrix multiplied by itself is `0`. -/
theorem matrices_of_bits :
    ¬ IsZeroDivisor (!![1, 1; 0, 1] : BitMatrix) ∧
    IsZeroDivisor (!![1, 1; 1, 1] : BitMatrix) ∧
    ¬ IsZeroDivisor (!![0, 1; 1, 1] : BitMatrix) ∧
    IsZeroDivisor (!![1, 0; 1, 0] : BitMatrix) ∧
    IsZeroDivisor (!![0, 1; 0, 0] : BitMatrix) ∧
    Nat.card BitMatrix = 16 ∧
    (∀ A : BitMatrix, A ≠ 0 → (IsUnit A ∨ IsZeroDivisor A) ∧ ¬ (IsUnit A ∧ IsZeroDivisor A)) ∧
    (∀ A : BitMatrix, IsUnit A ↔ A.det = 1) ∧
    ((!![1, 1; 0, 1] : BitMatrix).det = 1 ∧ (!![1, 1; 1, 1] : BitMatrix).det = 0 ∧
      (!![0, 1; 1, 1] : BitMatrix).det = 1 ∧ (!![1, 0; 1, 0] : BitMatrix).det = 0 ∧
      (!![0, 1; 0, 0] : BitMatrix).det = 0) ∧
    (!![1, 1; 1, 1] : BitMatrix) * !![1, 1; 1, 1] = 0 := by
  have dets : (!![1, 1; 0, 1] : BitMatrix).det = 1 ∧ (!![1, 1; 1, 1] : BitMatrix).det = 0 ∧
      (!![0, 1; 1, 1] : BitMatrix).det = 1 ∧ (!![1, 0; 1, 0] : BitMatrix).det = 0 ∧
      (!![0, 1; 0, 0] : BitMatrix).det = 0 := by
    simp only [Matrix.det_fin_two_of]
    decide
  have unit : ∀ A : BitMatrix, IsUnit A ↔ A.det = 1 := by
    have one : ∀ r : ZMod 2, IsUnit r ↔ r = 1 := by
      simp only [isUnit_iff_exists_inv]
      decide
    intro A
    rw [Matrix.isUnit_iff_isUnit_det, one]
  refine ⟨unit_not ((unit _).mpr dets.1), ?_, unit_not ((unit _).mpr dets.2.2.1), ?_, ?_, ?_,
    fun A hA => ⟨?_, fun h => unit_not h.1 h.2⟩, unit, dets, by decide⟩
  · exact ⟨by decide, !![1, 1; 1, 1], by decide, Or.inl (by decide)⟩
  · exact ⟨by decide, !![0, 0; 1, 0], by decide, Or.inl (by decide)⟩
  · exact ⟨by decide, !![0, 1; 0, 0], by decide, Or.inl (by decide)⟩
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · by_cases hu : IsUnit A
    · exact Or.inl hu
    · exact Or.inr ((isZeroDivisor_iff A).mpr (Or.inl (by
        by_contra h
        exact hu (unit_of_not_left hA h))))

/-! ### Is there a third kind? -/

/-- Every element other than `0` is a unit or a zero divisor. -/
def NoThirdKind (R : Type*) [Ring R] : Prop :=
  ∀ a : R, a ≠ 0 → IsUnit a ∨ IsZeroDivisor a

/-- `third-kind`: the fractions, the pairs of fractions and the real `2 × 2` matrices have no third
kind. In the integers `2`, in the polynomials over the bits `x`, and in the pairs of an integer and a
bit `(2, 1)` is neither a unit nor a zero divisor, nor `0`; so it can be cancelled on both sides. Also: a
pair of fractions is a unit exactly if both places are different from `0`, and otherwise it is killed
by `(1, 0)` or by `(0, 1)`; and a real `2 × 2` matrix `A` with `A X = 0` only for `X = 0` is a
unit. -/
theorem third_kind :
    (¬ NoThirdKind ℤ ∧ NoThirdKind ℚ ∧ NoThirdKind (ℚ × ℚ) ∧
      ¬ NoThirdKind (Polynomial (ZMod 2)) ∧ NoThirdKind (Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ NoThirdKind (ℤ × ZMod 2)) ∧
    ((2 : ℤ) ≠ 0 ∧ ¬ IsUnit (2 : ℤ) ∧ ¬ IsZeroDivisor (2 : ℤ)) ∧
    ((Polynomial.X : Polynomial (ZMod 2)) ≠ 0 ∧ ¬ IsUnit (Polynomial.X : Polynomial (ZMod 2)) ∧
      ¬ IsZeroDivisor (Polynomial.X : Polynomial (ZMod 2))) ∧
    (((2, 1) : ℤ × ZMod 2) ≠ 0 ∧ ¬ IsUnit ((2, 1) : ℤ × ZMod 2) ∧
      ¬ IsZeroDivisor ((2, 1) : ℤ × ZMod 2)) ∧
    -- what is not `0` and not a zero divisor can be cancelled
    (∀ (R : Type*) [Ring R] (a : R), a ≠ 0 → ¬ IsZeroDivisor a → ∀ x y : R,
      (a * x = a * y → x = y) ∧ (x * a = y * a → x = y)) ∧
    -- the reasons in the explanation
    (∀ z : ℚ × ℚ, (IsUnit z ↔ z.1 ≠ 0 ∧ z.2 ≠ 0) ∧
      (¬ (z.1 ≠ 0 ∧ z.2 ≠ 0) → z * (1, 0) = 0 ∨ z * (0, 1) = 0)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ X, A * X = 0 → X = 0) → IsUnit A) := by
  have hZ : (2 : ℤ) ≠ 0 ∧ ¬ IsUnit (2 : ℤ) ∧ ¬ IsZeroDivisor (2 : ℤ) := by
    refine ⟨by decide, fun h => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := h.exists_right_inv
      omega
    · rintro ⟨-, x, hx, h | h⟩ <;> omega
  have hX : (Polynomial.X : Polynomial (ZMod 2)) ≠ 0 ∧
      ¬ IsUnit (Polynomial.X : Polynomial (ZMod 2)) ∧
      ¬ IsZeroDivisor (Polynomial.X : Polynomial (ZMod 2)) := by
    refine ⟨Polynomial.X_ne_zero, Polynomial.not_isUnit_X, ?_⟩
    rintro ⟨h0, x, hx, h | h⟩
    · exact (mul_ne_zero h0 hx) h
    · exact (mul_ne_zero hx h0) h
  have hP : ((2, 1) : ℤ × ZMod 2) ≠ 0 ∧ ¬ IsUnit ((2, 1) : ℤ × ZMod 2) ∧
      ¬ IsZeroDivisor ((2, 1) : ℤ × ZMod 2) := by
    refine ⟨by decide, fun h => hZ.2.1 (Prod.isUnit_iff.mp h).1, ?_⟩
    rintro ⟨-, ⟨k, r⟩, hx, h⟩
    have h' : ((2, 1) : ℤ × ZMod 2) * (k, r) = 0 := h.elim id fun h => by rw [mul_comm, h]
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    simp only [one_mul] at h1 h2
    have hk : k = 0 := by omega
    exact hx (by rw [hk, h2]; rfl)
  have hQQ : ∀ z : ℚ × ℚ, (IsUnit z ↔ z.1 ≠ 0 ∧ z.2 ≠ 0) ∧
      (¬ (z.1 ≠ 0 ∧ z.2 ≠ 0) → z * (1, 0) = 0 ∨ z * (0, 1) = 0) := by
    rintro ⟨p, q⟩
    refine ⟨by rw [Prod.isUnit_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero], fun h => ?_⟩
    by_cases hp : p = 0
    · left; simp [hp]
    · have hq : q = 0 := by
        by_contra hq
        exact h ⟨hp, hq⟩
      right; simp [hq]
  refine ⟨⟨fun h => ?_, fun a ha => Or.inl (isUnit_iff_ne_zero.mpr ha), fun z hz => ?_, fun h => ?_,
    fun A hA => ?_, fun h => ?_⟩, hZ, hX, hP, fun R _ a ha h x y => ⟨fun e => ?_, fun e => ?_⟩, hQQ,
    fun A hA => ?_⟩
  · exact (h _ hZ.1).elim hZ.2.1 hZ.2.2
  · by_cases hu : IsUnit z
    · exact Or.inl hu
    · rcases (hQQ z).2 (fun h => hu ((hQQ z).1.mpr h)) with h | h
      · exact Or.inr ⟨hz, (1, 0), by simp, Or.inl h⟩
      · exact Or.inr ⟨hz, (0, 1), by simp, Or.inl h⟩
  · exact (h _ hX.1).elim hX.2.1 hX.2.2
  · exact (Arche.Developments.NineAtMost.Claim6.no_third_kind ℝ hA).1.imp_right
      fun h => (isZeroDivisor_iff A).mpr (Or.inl h.1)
  · exact (h _ hP.1).elim hP.2.1 hP.2.2
  · by_contra hxy
    exact h ⟨ha, x - y, sub_ne_zero.mpr hxy, Or.inl (by rw [mul_sub, e, sub_self])⟩
  · by_contra hxy
    exact h ⟨ha, x - y, sub_ne_zero.mpr hxy, Or.inr (by rw [sub_mul, e, sub_self])⟩
  · obtain ⟨B, hB⟩ := Arche.Developments.NineAtMost.Claim6.reach_one_left ℝ hA
    exact isUnit_iff_exists.mpr
      ⟨B, hB, Arche.Developments.NineAtMost.Claim6.other_side ℝ hB⟩

/-- A number `a + b √2` with fractions `a` and `b` determines `a` and `b`. -/
theorem sqrt_two_inj {a b c d : ℚ} (h : (a : ℝ) + b * √2 = c + d * √2) : a = c ∧ b = d := by
  have hb : b = d := by
    by_contra hne
    have h0 : ((b : ℝ) - d) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    refine irrational_sqrt_two ⟨(c - a) / (b - d), ?_⟩
    push_cast
    rw [div_eq_iff h0]
    linear_combination -h
  subst hb
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

/-- `one-is-a-value`: for fractions `a, b, c, d` the two equations hold exactly if `a = 3`, `b = -2`,
`c = -1` and `d = 1`. The equations between fractions in the explanation are equivalent to them. Also
the statements of the question: products of the numbers `a + b √2` are again such numbers, `a` and `b`
are determined by the number, so that `1` and `√2` form a basis over the fractions, and for each such
`z ≠ 0` some `x` of the same form has `z x = 1`. -/
theorem one_is_a_value :
    (∀ a b : ℚ, (3 + 2 * √2) * (a + b * √2) = 1 ↔ a = 3 ∧ b = -2) ∧
    (∀ c d : ℚ, (1 + √2) * (c + d * √2) = 1 ↔ c = -1 ∧ d = 1) ∧
    (∀ a b : ℚ, (3 + 2 * √2) * (a + b * √2) = 1 ↔ 3 * a + 4 * b = 1 ∧ 2 * a + 3 * b = 0) ∧
    (∀ c d : ℚ, (1 + √2) * (c + d * √2) = 1 ↔ c + 2 * d = 1 ∧ c + d = 0) ∧
    (∀ a b c d : ℚ, ((a : ℝ) + b * √2) * (c + d * √2) =
      ((a * c + 2 * b * d : ℚ) : ℝ) + ((a * d + b * c : ℚ) : ℝ) * √2) ∧
    (∀ a b c d : ℚ, (a : ℝ) + b * √2 = c + d * √2 → a = c ∧ b = d) ∧
    (∀ a b : ℚ, (a : ℝ) + b * √2 ≠ 0 → ∃ c d : ℚ, ((a : ℝ) + b * √2) * (c + d * √2) = 1) := by
  have sq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have mul : ∀ a b c d : ℚ, ((a : ℝ) + b * √2) * (c + d * √2) =
      ((a * c + 2 * b * d : ℚ) : ℝ) + ((a * d + b * c : ℚ) : ℝ) * √2 := by
    intro a b c d
    push_cast
    linear_combination (b * d : ℝ) * sq
  have one : ∀ a b c d : ℚ, ((a : ℝ) + b * √2) * (c + d * √2) = 1 ↔
      a * c + 2 * b * d = 1 ∧ a * d + b * c = 0 := by
    intro a b c d
    rw [mul]
    constructor
    · intro h
      exact sqrt_two_inj (by rw [h]; simp)
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      simp
  have e1 : ∀ a b : ℚ, (3 + 2 * √2) * (a + b * √2) = 1 ↔ 3 * a + 4 * b = 1 ∧ 2 * a + 3 * b = 0 := by
    intro a b
    have := one 3 2 a b
    push_cast at this
    rw [this]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e2 : ∀ c d : ℚ, (1 + √2) * (c + d * √2) = 1 ↔ c + 2 * d = 1 ∧ c + d = 0 := by
    intro c d
    have := one 1 1 c d
    push_cast at this
    rw [one_mul] at this
    rw [this]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨fun a b => ?_, fun c d => ?_, e1, e2, mul, fun a b c d => sqrt_two_inj, fun a b h => ?_⟩
  · rw [e1]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [e2]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · have hn : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
      intro h0
      have h1 : ((a : ℝ) + b * √2) * (a + (-b : ℚ) * √2) = 0 := by
        rw [mul, show a * a + 2 * b * -b = 0 by linarith, show a * -b + b * a = 0 by ring]
        simp
      have h2 : (a : ℝ) + (-b : ℚ) * √2 = (0 : ℚ) + (0 : ℚ) * √2 := by
        rw [(mul_eq_zero.mp h1).resolve_left h]; simp
      obtain ⟨ha, hb⟩ := sqrt_two_inj h2
      exact h (by rw [ha, neg_eq_zero.mp hb]; simp)
    refine ⟨a / (a ^ 2 - 2 * b ^ 2), -b / (a ^ 2 - 2 * b ^ 2), (one _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · field_simp
      ring
    · field_simp
      ring

end Arche.Drills.Items.NineAtMost

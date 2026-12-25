import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OneInFive

/-!
Certificates for the drills of `library/drills/dev.lin.det.division.one-in-five.yaml`.

`!![a, b; c, d]` is the matrix with the rows `(a, b)` and `(c, d)`, `A *ᵥ x` is the matrix `A` times the
column `x`, and "modulo `m`" is the ring `ZMod m`. Rows, columns and basis vectors are counted from `0`.
-/

open Module Matrix

/-! ### In place of a column -/

/-- Drill `dev.lin.det.division.one-in-five/without-dividing`. For all integers with `2x + y = b₁` and
`5x + 4y = b₂` one has `3x = 4b₁ - b₂` and `3y = -5b₁ + 2b₂`, and these are the only integer coefficients
that serve for all such `x, y, b₁, b₂`. The other parts are the explanation: the determinant is `3`, and
`3x` and `3y` are the determinants with the right side in the first and in the second column. -/
theorem without_dividing :
    (∀ x y b₁ b₂ : ℤ, 2 * x + y = b₁ → 5 * x + 4 * y = b₂ →
      3 * x = 4 * b₁ + (-1) * b₂ ∧ 3 * y = (-5) * b₁ + 2 * b₂) ∧
    (∀ p q : ℤ, (∀ x y b₁ b₂ : ℤ, 2 * x + y = b₁ → 5 * x + 4 * y = b₂ →
      3 * x = p * b₁ + q * b₂) → p = 4 ∧ q = -1) ∧
    (∀ p q : ℤ, (∀ x y b₁ b₂ : ℤ, 2 * x + y = b₁ → 5 * x + 4 * y = b₂ →
      3 * y = p * b₁ + q * b₂) → p = -5 ∧ q = 2) ∧
    (!![2, 1; 5, 4] : Matrix (Fin 2) (Fin 2) ℤ).det = 3 ∧
    ∀ x y b₁ b₂ : ℤ, 2 * x + y = b₁ → 5 * x + 4 * y = b₂ →
      (3 * x = !![b₁, 1; b₂, 4].det ∧ !![b₁, 1; b₂, 4].det = 4 * b₁ - b₂) ∧
      (3 * y = !![2, b₁; 5, b₂].det ∧ !![2, b₁; 5, b₂].det = 2 * b₂ - 5 * b₁) := by
  refine ⟨fun x y b₁ b₂ h h' => by omega, fun p q h => ?_, fun p q h => ?_, by simp [det_fin_two],
    fun x y b₁ b₂ h h' => ?_⟩
  · have h1 := h 1 0 2 5 (by norm_num) (by norm_num)
    have h2 := h 0 1 1 4 (by norm_num) (by norm_num)
    omega
  · have h1 := h 1 0 2 5 (by norm_num) (by norm_num)
    have h2 := h 0 1 1 4 (by norm_num) (by norm_num)
    omega
  · simp only [det_fin_two_of]
    omega

/-- The right side `(b₁, b₂)` is reached: there are integers `x, y` with `2x + y = b₁`, `5x + 4y = b₂`. -/
def Reached (b₁ b₂ : ℤ) : Prop := ∃ x y : ℤ, 2 * x + y = b₁ ∧ 5 * x + 4 * y = b₂

/-- Drill `dev.lin.det.division.one-in-five/which-are-reached`. The right sides `(1, 1)`, `(2, 5)` and
`(0, 3)` are reached, `(1, 0)` and `(3, 1)` are not. The other parts are the explanation: the determinant
is `3`; a right side is reached exactly if `3` divides `4b₁ - b₂`, and this holds exactly if `3` divides
`b₁ - b₂`; if `3x = 4b₁ - b₂`, then `x` and `y = b₁ - 2x` solve the equations; the five differences. -/
theorem which_are_reached :
    (Reached 1 1 ∧ ¬ Reached 1 0 ∧ Reached 2 5 ∧ ¬ Reached 3 1 ∧ Reached 0 3) ∧
    (!![2, 1; 5, 4] : Matrix (Fin 2) (Fin 2) ℤ).det = 3 ∧
    (∀ b₁ b₂ : ℤ, Reached b₁ b₂ ↔ 3 ∣ 4 * b₁ - b₂) ∧
    (∀ b₁ b₂ : ℤ, 3 ∣ 4 * b₁ - b₂ ↔ 3 ∣ b₁ - b₂) ∧
    (∀ b₁ b₂ x : ℤ, 3 * x = 4 * b₁ - b₂ →
      2 * x + (b₁ - 2 * x) = b₁ ∧ 5 * x + 4 * (b₁ - 2 * x) = b₂) ∧
    ((1 - 1 : ℤ) = 0 ∧ (1 - 0 : ℤ) = 1 ∧ (2 - 5 : ℤ) = -3 ∧ (3 - 1 : ℤ) = 2 ∧ (0 - 3 : ℤ) = -3) := by
  have key (b₁ b₂ : ℤ) : Reached b₁ b₂ ↔ 3 ∣ 4 * b₁ - b₂ := by
    constructor
    · rintro ⟨x, y, h, h'⟩
      exact ⟨x, by omega⟩
    · rintro ⟨x, h⟩
      exact ⟨x, b₁ - 2 * x, by omega, by omega⟩
  refine ⟨?_, by simp [det_fin_two], key, fun b₁ b₂ => by omega, fun b₁ b₂ x h => by omega,
    by norm_num⟩
  simp only [key]
  omega

/-! ### Is there an inverse? -/

/-- `B` is an inverse of the square matrix `A`, on both sides. -/
def IsInverse {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A B : Matrix n n R) : Prop :=
  A * B = 1 ∧ B * A = 1

/-- Over every commutative ring a square matrix has an inverse exactly if its determinant has one. -/
lemma exists_inverse_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) :
    (∃ B, IsInverse A B) ↔ IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨B, h, h'⟩
    exact ⟨⟨A, B, h, h'⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, u.mul_inv, u.inv_mul⟩

/-- A matrix has at most one inverse. -/
lemma IsInverse.unique {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {A B C : Matrix n n R}
    (h : IsInverse A B) (h' : IsInverse A C) : C = B :=
  left_inv_eq_right_inv h'.2 h.1

/-- Drill `dev.lin.det.division.one-in-five/integer-inverse`. The first, the fourth and the fifth matrix
have an inverse with integer entries, the second and the third have none. The other parts are the
explanation: the five determinants, and the rule for integer matrices of every size. -/
theorem integer_inverse :
    ((∃ B : Matrix (Fin 2) (Fin 2) ℤ, IsInverse !![3, 2; 4, 3] B) ∧
      (¬ ∃ B : Matrix (Fin 2) (Fin 2) ℤ, IsInverse !![2, 0; 0, 1] B) ∧
      (¬ ∃ B : Matrix (Fin 2) (Fin 2) ℤ, IsInverse !![1, 2; 3, 4] B) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℤ, IsInverse !![2, 5; 1, 2] B) ∧
      ∃ B : Matrix (Fin 2) (Fin 2) ℤ, IsInverse !![1, 9; 0, 1] B) ∧
    ((!![3, 2; 4, 3] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 2 ∧
      (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ).det = -2 ∧
      (!![2, 5; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 ∧
      (!![1, 9; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1) ∧
    ∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ),
      ((∃ B, IsInverse A B) ↔ IsUnit A.det) ∧ (IsUnit A.det ↔ A.det = 1 ∨ A.det = -1) := by
  refine ⟨?_, ?_, fun A => ⟨exists_inverse_iff A, Int.isUnit_iff⟩⟩
  · simp only [exists_inverse_iff, det_fin_two_of, Int.isUnit_iff]
    norm_num
  · simp only [det_fin_two_of]
    norm_num

/-- The matrix with the rows `(4, 1)` and `(2, 5)`, its entries read modulo `m`. -/
def modMatrix (m : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod m) := !![4, 1; 2, 5]

/-- Drill `dev.lin.det.division.one-in-five/invertible-modulo`. The matrix with the rows `(4, 1)` and
`(2, 5)` has an inverse modulo `5`, `7` and `25`, and none modulo `6` and `9`. The other parts are the
explanation: the determinant is `18`; for every `m` there is an inverse exactly if `18` has one modulo
`m`, and exactly if every common divisor of `18` and `m` is `1`; and `3` divides `18`, `6` and `9`. -/
theorem invertible_modulo :
    ((∃ B, IsInverse (modMatrix 5) B) ∧ (¬ ∃ B, IsInverse (modMatrix 6) B) ∧
      (∃ B, IsInverse (modMatrix 7) B) ∧ (¬ ∃ B, IsInverse (modMatrix 9) B) ∧
      ∃ B, IsInverse (modMatrix 25) B) ∧
    (!![4, 1; 2, 5] : Matrix (Fin 2) (Fin 2) ℤ).det = 18 ∧
    (∀ m : ℕ, (modMatrix m).det = 18) ∧
    (∀ m : ℕ, ((∃ B, IsInverse (modMatrix m) B) ↔ IsUnit (18 : ZMod m)) ∧
      (IsUnit (18 : ZMod m) ↔ ∀ d : ℕ, d ∣ 18 → d ∣ m → d = 1)) ∧
    (3 ∣ 18 ∧ 3 ∣ 6 ∧ 3 ∣ 9) := by
  have hd (m : ℕ) : (modMatrix m).det = 18 := by
    rw [modMatrix, det_fin_two_of]; norm_num
  have hu (m : ℕ) : IsUnit (18 : ZMod m) ↔ Nat.Coprime 18 m := by
    exact_mod_cast ZMod.isUnit_iff_coprime 18 m
  have hi (m : ℕ) : (∃ B, IsInverse (modMatrix m) B) ↔ IsUnit (18 : ZMod m) := by
    rw [exists_inverse_iff, hd]
  refine ⟨?_, by simp [det_fin_two], hd, fun m => ⟨hi m, ?_⟩, by norm_num⟩
  · simp only [hi, hu]
    decide
  · rw [hu]
    exact ⟨fun h d h1 h2 => Nat.eq_one_of_dvd_coprimes h h1 h2,
      fun h => h _ (Nat.gcd_dvd_left 18 m) (Nat.gcd_dvd_right 18 m)⟩

/-- The inverse of the matrix with the rows `(5, 7)` and `(3, 4)`, over any commutative ring. -/
lemma inverse_key {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R) :
    IsInverse !![5, 7; 3, 4] B ↔ B = !![-4, 7; 3, -5] := by
  have h : IsInverse (!![5, 7; 3, 4] : Matrix (Fin 2) (Fin 2) R) !![-4, 7; 3, -5] := by
    constructor <;>
    · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      congr! 3 <;> norm_num
  exact ⟨fun h' => h.unique h', fun e => e ▸ h⟩

/-- Drill `dev.lin.det.division.one-in-five/inverse-of-two-by-two`. The matrix with the rows `(5, 7)` and
`(3, 4)` has exactly one inverse, with the rows `(-4, 7)` and `(3, -5)`. This holds over the integers, and
over every commutative ring. The other parts are the explanation: the determinant is `-1`, its inverse is
`-1`, and the inverse matrix is `-1` times the adjugate. -/
theorem inverse_of_two_by_two :
    (∀ B : Matrix (Fin 2) (Fin 2) ℤ, IsInverse !![5, 7; 3, 4] B ↔ B = !![-4, 7; 3, -5]) ∧
    (∀ {R : Type*} [CommRing R] (B : Matrix (Fin 2) (Fin 2) R),
      IsInverse !![5, 7; 3, 4] B ↔ B = !![-4, 7; 3, -5]) ∧
    (!![5, 7; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 ∧ (-1 : ℤ) * -1 = 1 ∧
    (!![5, 7; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ).adjugate = !![4, -7; -3, 5] ∧
    (-1 : ℤ) • (!![4, -7; -3, 5] : Matrix (Fin 2) (Fin 2) ℤ) = !![-4, 7; 3, -5] := by
  refine ⟨inverse_key, inverse_key, by simp [det_fin_two], by norm_num, adjugate_fin_two_of _ _ _ _, by decide⟩

/-- Drill `dev.lin.det.division.one-in-five/inverse-modulo-7`. If `a, b, c, d` are numbers from `0` to `6`,
then the matrix with the rows `(a, b)` and `(c, d)` is the inverse of the one with the rows `(2, 1)` and
`(5, 4)` modulo `7` exactly if they are `6, 2, 3, 3`. The other parts are the explanation: the determinant
is `3`; `3 · 5 = 15 = 1` modulo `7`; the adjugate; `5` times it, over the integers; and its remainders. -/
theorem inverse_modulo_7 :
    (∀ a b c d : ℕ, a ≤ 6 → b ≤ 6 → c ≤ 6 → d ≤ 6 →
      (IsInverse (!![2, 1; 5, 4] : Matrix (Fin 2) (Fin 2) (ZMod 7)) !![(a : ZMod 7), b; c, d] ↔
        a = 6 ∧ b = 2 ∧ c = 3 ∧ d = 3)) ∧
    (!![2, 1; 5, 4] : Matrix (Fin 2) (Fin 2) ℤ).det = 3 ∧
    ((3 * 5 : ℤ) = 15 ∧ (15 : ZMod 7) = 1) ∧
    (!![2, 1; 5, 4] : Matrix (Fin 2) (Fin 2) ℤ).adjugate = !![4, -1; -5, 2] ∧
    (5 : ℤ) • (!![4, -1; -5, 2] : Matrix (Fin 2) (Fin 2) ℤ) = !![20, -5; -25, 10] ∧
    (!![20, -5; -25, 10] : Matrix (Fin 2) (Fin 2) (ZMod 7)) = !![6, 2; 3, 3] := by
  have h : IsInverse (!![2, 1; 5, 4] : Matrix (Fin 2) (Fin 2) (ZMod 7)) !![6, 2; 3, 3] := by
    constructor <;> decide
  have cast (a k : ℕ) (ha : a ≤ 6) (hk : k ≤ 6) (e : (a : ZMod 7) = k) : a = k := by
    rw [ZMod.natCast_eq_natCast_iff'] at e
    omega
  refine ⟨fun a b c d ha hb hc hd => ⟨fun h' => ?_, ?_⟩, by simp [det_fin_two],
    ⟨by norm_num, by decide⟩, adjugate_fin_two_of _ _ _ _, by decide, by decide⟩
  · have e := h.unique h'
    exact ⟨cast a 6 ha (by norm_num) (congrFun₂ e 0 0), cast b 2 hb (by norm_num) (congrFun₂ e 0 1),
      cast c 3 hc (by norm_num) (congrFun₂ e 1 0), cast d 3 hd (by norm_num) (congrFun₂ e 1 1)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact h

/-! ### Three kinds of matrices -/

/-- A matrix sends only `0` to `0` exactly if `x ↦ Ax` is injective. -/
lemma not_injective_iff {n R : Type*} [Fintype n] [CommRing R] (A : Matrix n n R) :
    ¬ Function.Injective (fun x : n → R => A *ᵥ x) ↔ ∃ x : n → R, x ≠ 0 ∧ A *ᵥ x = 0 := by
  have h := injective_iff_map_eq_zero A.mulVecLin
  simp only [mulVecLin_apply] at h
  rw [show (fun x : n → R => A *ᵥ x) = A.mulVecLin from rfl, h]
  push Not
  exact exists_congr fun x => and_comm

/-- Over every commutative ring `x ↦ Ax` is surjective exactly if the determinant has an inverse. -/
lemma surjective_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) :
    Function.Surjective (fun x : n → R => A *ᵥ x) ↔ IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.mulVec_surjective_iff_isUnit

/-- Over the integers `x ↦ Ax` is injective exactly if the determinant is not `0`. -/
lemma injective_iff {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    Function.Injective (fun x : n → ℤ => A *ᵥ x) ↔ A.det ≠ 0 := by
  rw [← not_iff_not, not_injective_iff, not_not]
  exact Matrix.exists_mulVec_eq_zero_iff

/-- Over the integers `x ↦ Ax` is surjective exactly if the determinant is `1` or `-1`. -/
lemma surjective_iff_int {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    Function.Surjective (fun x : n → ℤ => A *ᵥ x) ↔ A.det = 1 ∨ A.det = -1 := by
  rw [surjective_iff, Int.isUnit_iff]

/-- The map `x ↦ Ax` on columns of integers is injective and not surjective. -/
def OnlyInjective (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Function.Injective (fun x : Fin 2 → ℤ => A *ᵥ x) ∧
    ¬ Function.Surjective (fun x : Fin 2 → ℤ => A *ᵥ x)

/-- Drill `dev.lin.det.division.one-in-five/injective-not-surjective`. The first and the fourth matrix give
a map that is injective and not surjective, the other three do not. The other parts are the explanation:
the five determinants, and the two rules for integer matrices of every size. -/
theorem injective_not_surjective :
    (OnlyInjective !![1, 1; -1, 1] ∧ ¬ OnlyInjective !![2, 4; 1, 2] ∧
      ¬ OnlyInjective !![2, 1; 1, 1] ∧ OnlyInjective !![3, 0; 0, 1] ∧
      ¬ OnlyInjective !![0, 1; 1, 0]) ∧
    ((!![1, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 2 ∧
      (!![2, 4; 1, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 0 ∧
      (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![3, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 3 ∧
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1) ∧
    ∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ),
      (Function.Injective (fun x : n → ℤ => A *ᵥ x) ↔ A.det ≠ 0) ∧
      (Function.Surjective (fun x : n → ℤ => A *ᵥ x) ↔ A.det = 1 ∨ A.det = -1) := by
  refine ⟨?_, ?_, fun A => ⟨injective_iff A, surjective_iff_int A⟩⟩
  · simp only [OnlyInjective, injective_iff, surjective_iff_int, det_fin_two_of]
    norm_num
  · simp only [det_fin_two_of]
    norm_num

/-- There are finitely many columns modulo `m`, so a map that is not surjective is not injective. -/
lemma count_columns {m : ℕ} [NeZero m] {n : Type*} [Fintype n] (A : Matrix n n (ZMod m)) :
    ¬ Function.Surjective (fun x : n → ZMod m => A *ᵥ x) →
      ¬ Function.Injective (fun x : n → ZMod m => A *ᵥ x) :=
  mt Finite.surjective_of_injective

/-- Modulo `m`, a square matrix whose determinant has no inverse sends some column `x ≠ 0` to `0`. -/
lemma no_third_case {m : ℕ} [NeZero m] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n (ZMod m)) (h : ¬ IsUnit A.det) : ∃ x : n → ZMod m, x ≠ 0 ∧ A *ᵥ x = 0 :=
  (not_injective_iff A).1 (count_columns A (mt (surjective_iff A).1 h))

/-- Drill `dev.lin.det.division.one-in-five/modulo-no-third-case`. Yes: for `m ≥ 2` and every square matrix
`A` of any size with entries modulo `m`, if `det A` has no inverse, there is a column `x ≠ 0` with
`Ax = 0`. The other parts are the explanation: a number `d` without an inverse modulo `m` has a common
divisor `g > 1` with `m`, and for each such `g` the number `r = m / g` is not `0` modulo `m`, but `m`
divides `rd`; if some `r ≠ 0` makes the determinant `0`, there is such a column, and conversely; there are
finitely many columns; the map is surjective exactly if `det A` has an inverse; and a map that is not
surjective is not injective. -/
theorem modulo_no_third_case (m : ℕ) (hm : 2 ≤ m) :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (ZMod m)), ¬ IsUnit A.det →
      ∃ x : n → ZMod m, x ≠ 0 ∧ A *ᵥ x = 0) ∧
    (∀ d : ℕ, ¬ IsUnit (d : ZMod m) → ∃ g, 1 < g ∧ g ∣ d ∧ g ∣ m) ∧
    (∀ d g : ℕ, 1 < g → g ∣ d → g ∣ m → ((m / g : ℕ) : ZMod m) ≠ 0 ∧ m ∣ m / g * d) ∧
    ∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (ZMod m)),
      ((∃ r : ZMod m, r ≠ 0 ∧ r * A.det = 0) ↔ ∃ x : n → ZMod m, x ≠ 0 ∧ A *ᵥ x = 0) ∧
      Finite (n → ZMod m) ∧
      (Function.Surjective (fun x : n → ZMod m => A *ᵥ x) ↔ IsUnit A.det) ∧
      (¬ Function.Surjective (fun x : n → ZMod m => A *ᵥ x) →
        ¬ Function.Injective (fun x : n → ZMod m => A *ᵥ x)) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨no_third_case, fun d hd => ?_, fun d g hg hd hgm => ⟨?_, ?_⟩, fun A => ⟨⟨?_, ?_⟩, inferInstance,
    surjective_iff A, count_columns A⟩⟩
  · rw [ZMod.isUnit_iff_coprime] at hd
    have : 0 < Nat.gcd d m := Nat.gcd_pos_of_pos_right d (by omega)
    exact ⟨Nat.gcd d m, by unfold Nat.Coprime at hd; omega, Nat.gcd_dvd_left d m, Nat.gcd_dvd_right d m⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd (by omega) hgm) (by omega))
      (Nat.div_lt_self (by omega) hg)
  · obtain ⟨k, rfl⟩ := hd
    exact ⟨k, by rw [← mul_assoc, Nat.div_mul_cancel hgm]⟩
  · rintro ⟨r, hr, h⟩
    exact no_third_case A fun u => hr (u.mul_left_eq_zero.1 h)
  · rintro ⟨x, hx, h⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    refine ⟨x i, hi, ?_⟩
    have := congrArg (fun y => A.adjugate *ᵥ y) h
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
    simpa [mul_comm] using congrFun this i

/-! ### Bases and their kinds -/

/-- The pair `v, w` is a basis of the pairs of integers: every pair of integers is in exactly one way a
combination `s v + t w` with integers `s` and `t`. -/
def IsBasisPair (v w : Fin 2 → ℤ) : Prop := ∀ p : Fin 2 → ℤ, ∃! c : ℤ × ℤ, c.1 • v + c.2 • w = p

/-- A pair is a basis of the pairs of integers exactly if its determinant is `1` or `-1`. -/
lemma isBasisPair_iff (v w : Fin 2 → ℤ) :
    IsBasisPair v w ↔ !![v 0, w 0; v 1, w 1].det = 1 ∨ !![v 0, w 0; v 1, w 1].det = -1 := by
  have e (x : Fin 2 → ℤ) : !![v 0, w 0; v 1, w 1] *ᵥ x = x 0 • v + x 1 • w := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [← Int.isUnit_iff]
  constructor
  · intro h
    refine (surjective_iff _).1 fun p => ?_
    obtain ⟨c, hc, -⟩ := h p
    exact ⟨![c.1, c.2], by simpa [e] using hc⟩
  · intro h p
    obtain ⟨x, hx⟩ := (surjective_iff _).2 h p
    have inj := (injective_iff !![v 0, w 0; v 1, w 1]).2 h.ne_zero
    refine ⟨(x 0, x 1), by simpa [e] using hx, fun c hc => ?_⟩
    have : ![c.1, c.2] = x := inj (by
      change !![v 0, w 0; v 1, w 1] *ᵥ ![c.1, c.2] = !![v 0, w 0; v 1, w 1] *ᵥ x
      rw [show !![v 0, w 0; v 1, w 1] *ᵥ x = p from hx, e]
      simpa using hc)
    rw [← this]
    simp

/-- Drill `dev.lin.det.division.one-in-five/bases-of-integer-pairs`. The first, the third and the fifth
pair are bases of the pairs of integers, the second and the fourth are not. The other parts are the
explanation: the five determinants, with the vectors as columns, and the rule for all pairs. -/
theorem bases_of_integer_pairs :
    (IsBasisPair ![2, 1] ![1, 1] ∧ ¬ IsBasisPair ![2, 0] ![0, 1] ∧ IsBasisPair ![3, 2] ![4, 3] ∧
      ¬ IsBasisPair ![1, 2] ![2, 1] ∧ IsBasisPair ![1, 5] ![0, -1]) ∧
    ((!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 2 ∧
      (!![3, 4; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
      (!![1, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = -3 ∧
      (!![1, 0; 5, -1] : Matrix (Fin 2) (Fin 2) ℤ).det = -1) ∧
    ∀ v w : Fin 2 → ℤ,
      (IsBasisPair v w ↔ IsUnit !![v 0, w 0; v 1, w 1].det) ∧
      (IsUnit !![v 0, w 0; v 1, w 1].det ↔
        !![v 0, w 0; v 1, w 1].det = 1 ∨ !![v 0, w 0; v 1, w 1].det = -1) := by
  refine ⟨?_, ?_, fun v w => ⟨by rw [isBasisPair_iff, Int.isUnit_iff], Int.isUnit_iff⟩⟩
  · simp only [isBasisPair_iff, det_fin_two_of]
    norm_num
  · simp only [det_fin_two_of]
    norm_num

/-- Two bases have the same orientation: the determinant of the matrix that expresses the vectors of `c`
by those of `b` is positive. -/
def SameOrientation {V : Type*} [AddCommGroup V] [Module ℝ V] (b c : Basis (Fin 3) ℝ V) : Prop :=
  0 < (b.toMatrix c).det

/-- If the determinant of the coordinates of three vectors is `d ≠ 0`, they are a basis, and it has the
same orientation as `b` exactly if `d` is positive. -/
lemma orientation_of_det {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin 3) ℝ V)
    (v : Fin 3 → V) (d : ℝ) (hd : d ≠ 0) (h : (b.toMatrix v).det = d) :
    ∃ c : Basis (Fin 3) ℝ V, ⇑c = v ∧ (SameOrientation b c ↔ 0 < d) := by
  obtain ⟨li, sp⟩ := (Module.Basis.is_basis_iff_det b).2 (by rw [Basis.det_apply, h]; exact hd.isUnit)
  refine ⟨Basis.mk li sp.ge, Basis.coe_mk _ _, ?_⟩
  rw [SameOrientation, Basis.coe_mk, h]

/-- Drill `dev.lin.det.division.one-in-five/same-orientation`, for every basis `b` of every real space of
dimension `3`. Each of the five triples is a basis; the first, the fourth and the fifth have the same
orientation as `b`, the second and the third have not. The other parts are the question and the
explanation: it does not matter which basis is expressed by the other; the five determinants
are `1, -1, -1, 1, 1`; an exchange of two vectors of any triple changes the sign of the determinant; and
adding one vector of a triple to another does not change it. -/
theorem same_orientation {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin 3) ℝ V) :
    ((∃ c : Basis (Fin 3) ℝ V, ⇑c = ![b 1, b 2, b 0] ∧ SameOrientation b c) ∧
      (∃ c : Basis (Fin 3) ℝ V, ⇑c = ![b 1, b 0, b 2] ∧ ¬ SameOrientation b c) ∧
      (∃ c : Basis (Fin 3) ℝ V, ⇑c = ![-b 0, -b 1, -b 2] ∧ ¬ SameOrientation b c) ∧
      (∃ c : Basis (Fin 3) ℝ V, ⇑c = ![-b 0, -b 1, b 2] ∧ SameOrientation b c) ∧
      ∃ c : Basis (Fin 3) ℝ V, ⇑c = ![b 0 + b 1, b 1, b 2] ∧ SameOrientation b c) ∧
    (∀ c : Basis (Fin 3) ℝ V, SameOrientation b c ↔ SameOrientation c b) ∧
    ((b.toMatrix ![b 1, b 2, b 0]).det = 1 ∧ (b.toMatrix ![b 1, b 0, b 2]).det = -1 ∧
      (b.toMatrix ![-b 0, -b 1, -b 2]).det = -1 ∧ (b.toMatrix ![-b 0, -b 1, b 2]).det = 1 ∧
      (b.toMatrix ![b 0 + b 1, b 1, b 2]).det = 1) ∧
    (∀ (v : Fin 3 → V) (i j : Fin 3), i ≠ j →
      (b.toMatrix (v ∘ Equiv.swap i j)).det = -(b.toMatrix v).det) ∧
    ∀ (v : Fin 3 → V) (i j : Fin 3), i ≠ j →
      (b.toMatrix (Function.update v i (v i + v j))).det = (b.toMatrix v).det := by
  have d1 : (b.toMatrix ![b 1, b 2, b 0]).det = 1 := by
    simp [det_fin_three, Basis.toMatrix_apply]
  have d2 : (b.toMatrix ![b 1, b 0, b 2]).det = -1 := by
    simp [det_fin_three, Basis.toMatrix_apply]
  have d3 : (b.toMatrix ![-b 0, -b 1, -b 2]).det = -1 := by
    simp [det_fin_three, Basis.toMatrix_apply]
  have d4 : (b.toMatrix ![-b 0, -b 1, b 2]).det = 1 := by
    simp [det_fin_three, Basis.toMatrix_apply]
  have d5 : (b.toMatrix ![b 0 + b 1, b 1, b 2]).det = 1 := by
    simp [det_fin_three, Basis.toMatrix_apply]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun c => ?_, ⟨d1, d2, d3, d4, d5⟩, fun v i j hij => ?_,
    fun v i j hij => ?_⟩
  · obtain ⟨c, h, h'⟩ := orientation_of_det b _ 1 (by norm_num) d1
    exact ⟨c, h, h'.2 (by norm_num)⟩
  · obtain ⟨c, h, h'⟩ := orientation_of_det b _ (-1) (by norm_num) d2
    exact ⟨c, h, fun k => absurd (h'.1 k) (by norm_num)⟩
  · obtain ⟨c, h, h'⟩ := orientation_of_det b _ (-1) (by norm_num) d3
    exact ⟨c, h, fun k => absurd (h'.1 k) (by norm_num)⟩
  · obtain ⟨c, h, h'⟩ := orientation_of_det b _ 1 (by norm_num) d4
    exact ⟨c, h, h'.2 (by norm_num)⟩
  · obtain ⟨c, h, h'⟩ := orientation_of_det b _ 1 (by norm_num) d5
    exact ⟨c, h, h'.2 (by norm_num)⟩
  · have h : (b.toMatrix c).det * (c.toMatrix b).det = 1 := by
      rw [← det_mul, Basis.toMatrix_mul_toMatrix_flip, det_one]
    exact pos_iff_pos_of_mul_pos (by rw [h]; exact one_pos)
  · simpa only [Basis.det_apply] using b.det.map_swap v hij
  · rw [Basis.toMatrix_update, map_add, FunLike.coe_add]
    exact det_updateCol_add_self (b.toMatrix v) hij

end Arche.Drills.Items.OneInFive

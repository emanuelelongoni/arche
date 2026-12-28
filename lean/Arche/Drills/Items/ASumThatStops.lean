import Arche.Lessons.Next.N1Cancel.Paths
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ASumThatStops

/-!
Certificates for the drills of
`library/drills/dev.ring.cancel.paths.a-sum-that-stops.yaml`.

The clock with `n` hours is `ZMod n`. Points of a network are numbered from `0` here, so the point
`i` of a drill is `i - 1`. A path with `k` steps is the sequence of the `k + 1` points that it
visits, and each step goes along an arrow (`Path` and `AllPaths` in the certificate of
`ring.cancel.paths`).
-/

open Arche.Lessons.Next.N1Cancel.Paths

/-! ### Correct the mistake -/

/-- `thousand-hours`: on the clock with `1000` hours `10³ = 0`, the only inverse of `991` is `111`,
and the only inverse of `11` is `91`. The way of the explanation: `991 = 1 - 10` and
`1 + 10 + 100 = 111`, and `11 = 1 - (-10)` and `1 - 10 + 100 = 91`. The two products are `110001`
and `1001`, with the remainder `1`. -/
theorem thousand_hours :
    (10 : ZMod 1000) ^ 3 = 0 ∧
    (∀ x : ZMod 1000, 991 * x = 1 ↔ x = 111) ∧
    (∀ x : ZMod 1000, 11 * x = 1 ↔ x = 91) ∧
    ((991 : ZMod 1000) = 1 - 10 ∧ (1 + 10 + 100 : ZMod 1000) = 111) ∧
    ((11 : ZMod 1000) = 1 - -10 ∧ (1 - 10 + 100 : ZMod 1000) = 91) ∧
    (991 * 111 = 110001 ∧ 11 * 91 = 1001 ∧ 110001 % 1000 = 1 ∧ 1001 % 1000 = 1) := by
  have h1 : (991 : ZMod 1000) * 111 = 1 := by decide
  have h2 : (11 : ZMod 1000) * 91 = 1 := by decide
  refine ⟨by decide, fun x => ⟨fun h => ?_, ?_⟩, fun x => ⟨fun h => ?_, ?_⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, by norm_num⟩
  · linear_combination 111 * h - x * h1
  · rintro rfl
    exact h1
  · linear_combination 91 * h - x * h2
  · rintro rfl
    exact h2

section Derivative

open Polynomial

/-- `second-derivative`: for real `a, b, c, d` the polynomial `f = x⁴ + ax³ + bx² + cx + d` satisfies
`f - f'' = x⁴` exactly if `a = 0`, `b = 12`, `c = 0` and `d = 24`. If `E` takes the second
derivative, then `E³` is `0` on all polynomials of degree at most `4`, and
`(1 + E + E²)x⁴ = x⁴ + 12x² + 24`, whose second derivative is `12x² + 24`. -/
theorem second_derivative :
    (∀ a b c d : ℝ,
      let f : ℝ[X] := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
      f - derivative (derivative f) = X ^ 4 ↔ a = 0 ∧ b = 12 ∧ c = 0 ∧ d = 24) ∧
    (let E : ℝ[X] → ℝ[X] := fun p => derivative (derivative p);
      (∀ p : ℝ[X], p.natDegree ≤ 4 → E (E (E p)) = 0) ∧
      X ^ 4 + E (X ^ 4) + E (E (X ^ 4)) = X ^ 4 + 12 * X ^ 2 + 24 ∧
      E (X ^ 4 + 12 * X ^ 2 + 24) = 12 * X ^ 2 + 24) := by
  have d2 : ∀ a b c d : ℝ,
      derivative (derivative (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : ℝ[X])) =
        C 12 * X ^ 2 + C (6 * a) * X + C (2 * b) := fun a b c d => by
    simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X, derivative_C,
      C_mul, map_natCast]
    simp only [map_ofNat, derivative_natCast, derivative_zero, derivative_one]
    push_cast
    ring
  refine ⟨fun a b c d => ⟨fun h => ?_, ?_⟩, fun p hp => ?_, ?_, ?_⟩
  · rw [d2] at h
    have h3 := congrArg (fun p : ℝ[X] => p.coeff 3) h
    have h2 := congrArg (fun p : ℝ[X] => p.coeff 2) h
    have h1 := congrArg (fun p : ℝ[X] => p.coeff 1) h
    have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
    simp [coeff_X, coeff_C, coeff_X_pow] at h0 h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rw [d2]
    simp only [mul_zero, C_0, zero_mul, add_zero]
    rw [show (2 * 12 : ℝ) = 24 by norm_num]
    ring
  · exact iterate_derivative_eq_zero (x := 6) (by omega)
  · have h1 := d2 0 0 0 0
    have h2 : derivative (derivative (C 12 * X ^ 2 : ℝ[X])) = 24 := by
      rw [derivative_C_mul, derivative_C_mul, derivative_X_sq, derivative_C_mul, derivative_X,
        mul_one, ← C_mul, show (12 * 2 : ℝ) = 24 by norm_num, map_ofNat]
    simp only [mul_zero, C_0, zero_mul, add_zero] at h1
    simp only [h1, h2]
    simp only [map_ofNat]
  · have h1 := d2 0 12 0 24
    simp only [mul_zero, C_0, zero_mul, add_zero] at h1
    rw [show (2 * 12 : ℝ) = 24 by norm_num] at h1
    simpa only [map_ofNat] using h1

end Derivative

/-- The `2 × 2` matrix with a single `1` in the upper right corner. -/
def upper : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]

/-- The `2 × 2` matrix with a single `1` in the lower left corner. -/
def lower : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]

/-- `sums-of-nilpotents`: in every ring, `1 + a` is a unit if `a` is nilpotent, and `a + b` is
nilpotent if `a` and `b` are nilpotent and `ab = ba`. The other three statements are not always
true. The matrices `a` and `b` with a single `1` in the upper right and in the lower left corner
have the square `0`, but `(a + b)² = 1` and `(ab)² = ab ≠ 0`, and neither `a + b` nor `ab` is
nilpotent. And among the fractions `1 - 3 = -2` is a unit and `3` is not nilpotent. -/
theorem sums_of_nilpotents :
    (∀ (R : Type*) [Ring R] (a : R), IsNilpotent a → IsUnit (1 + a)) ∧
    (∀ (R : Type*) [Ring R] (a b : R), IsNilpotent a → IsNilpotent b → a * b = b * a →
      IsNilpotent (a + b)) ∧
    (upper ^ 2 = 0 ∧ lower ^ 2 = 0 ∧ IsNilpotent upper ∧ IsNilpotent lower ∧
      ((upper + lower) ^ 2 = 1 ∧ ¬ IsNilpotent (upper + lower)) ∧
      ((upper * lower) ^ 2 = upper * lower ∧ upper * lower ≠ 0 ∧
        ¬ IsNilpotent (upper * lower))) ∧
    ((1 - 3 : ℚ) = -2 ∧ IsUnit (1 - 3 : ℚ) ∧ ¬ IsNilpotent (3 : ℚ)) := by
  have u2 : upper ^ 2 = 0 := by decide
  have l2 : lower ^ 2 = 0 := by decide
  have s2 : (upper + lower) ^ 2 = 1 := by decide
  have p2 : (upper * lower) ^ 2 = upper * lower := by decide
  have p0 : upper * lower ≠ 0 := by decide
  refine ⟨fun R _ a h => h.isUnit_one_add, fun R _ a b ha hb h => Commute.isNilpotent_add h ha hb,
    ⟨u2, l2, ⟨2, u2⟩, ⟨2, l2⟩, ⟨s2, ?_⟩, p2, p0, ?_⟩, by norm_num, by norm_num, ?_⟩
  · intro h
    have h1 := h.pow_succ 1
    rw [s2] at h1
    exact not_isNilpotent_one h1
  · intro h
    exact p0 (IsIdempotentElem.eq_zero_of_isNilpotent (by rw [IsIdempotentElem, ← sq, p2]) h)
  · rw [isNilpotent_iff_eq_zero]
    norm_num

/-! ### Count without listing -/

/-- If no path returns and `B` satisfies `(1 - A)B = 1`, then `B` counts all paths. -/
theorem count_of_inverse {V : Type*} [Fintype V] [DecidableEq V] {arrow : V → V → Prop}
    [DecidableRel arrow] (hno : ∀ k, 1 ≤ k → ∀ i, IsEmpty (Path arrow k i i)) (B : Matrix V V ℤ)
    (hB : (1 - adj arrow) * B = 1) (i j : V) : (Nat.card (AllPaths arrow i j) : ℤ) = B i j := by
  obtain ⟨-, -, -, h⟩ := paths.1 V arrow hno
  have h1 := left_inv_eq_right_inv h hB
  exact congrFun (congrFun h1 i) j

/-- On `n` points in a row, with all arrows that go up, `2^(j - i - 1)` for `i < j`, and `1` on the
diagonal. -/
def upB (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then 1 else if i < j then 2 ^ (j.1 - i.1 - 1) else 0

/-- The numbers `1, 2, 3, 4, 6, 12`. -/
def divs : Fin 6 → ℕ := ![1, 2, 3, 4, 6, 12]

/-- An arrow from a number to each other number of the list that it divides. -/
def divArrow (i j : Fin 6) : Prop := divs i ≠ divs j ∧ divs i ∣ divs j

instance : DecidableRel divArrow := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The numbers of paths in the network of the divisors of `12`. -/
def divB : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 1, 1, 2, 3, 8; 0, 1, 0, 1, 1, 3; 0, 0, 1, 0, 1, 2; 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 1, 1;
    0, 0, 0, 0, 0, 1]

/-- `all-upward-arrows`: with all arrows from `i` to `j` for `i < j` there are `8` paths from the
first to the last of five points and `256` from the first to the last of ten. In the network of the
divisors `1, 2, 3, 4, 6, 12`, with an arrow from each to each other that it divides, there are `8`
paths from `1` to `12`, and the eight paths that the explanation names are such paths. In all three
networks no path with at least one step returns to its start. In every finite network with this
property the numbers of paths are the entries of the two-sided inverse of `1 - A`. -/
theorem all_upward_arrows :
    Nat.card (AllPaths (fun i j : Fin 5 => i < j) 0 4) = 8 ∧
    Nat.card (AllPaths (fun i j : Fin 10 => i < j) 0 9) = 256 ∧
    Nat.card (AllPaths divArrow 0 5) = 8 ∧
    (8 = 2 ^ 3 ∧ 256 = 2 ^ 8) ∧
    (divs 0 = 1 ∧ divs 5 = 12 ∧
      IsPath divArrow 1 0 5 ![0, 5] ∧
      IsPath divArrow 2 0 5 ![0, 1, 5] ∧ IsPath divArrow 2 0 5 ![0, 2, 5] ∧
      IsPath divArrow 2 0 5 ![0, 3, 5] ∧ IsPath divArrow 2 0 5 ![0, 4, 5] ∧
      IsPath divArrow 3 0 5 ![0, 1, 3, 5] ∧ IsPath divArrow 3 0 5 ![0, 1, 4, 5] ∧
      IsPath divArrow 3 0 5 ![0, 2, 4, 5]) ∧
    ((∀ k, 1 ≤ k → ∀ i, IsEmpty (Path (fun i j : Fin 5 => i < j) k i i)) ∧
      (∀ k, 1 ≤ k → ∀ i, IsEmpty (Path (fun i j : Fin 10 => i < j) k i i)) ∧
      ∀ k, 1 ≤ k → ∀ i, IsEmpty (Path divArrow k i i)) ∧
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (arrow : V → V → Prop) [DecidableRel arrow],
      (∀ k, 1 ≤ k → ∀ i, IsEmpty (Path arrow k i i)) →
      (∀ i j, Finite (AllPaths arrow i j)) ∧
      (1 - adj arrow) * (Matrix.of fun i j => (Nat.card (AllPaths arrow i j) : ℤ)) = 1 ∧
      (Matrix.of fun i j => (Nat.card (AllPaths arrow i j) : ℤ)) * (1 - adj arrow) = 1) := by
  have h5 : ∀ k, 1 ≤ k → ∀ i, IsEmpty (Path (fun i j : Fin 5 => i < j) k i i) :=
    no_return (fun i : Fin 5 => i.1) fun _ _ h => h
  have h10 : ∀ k, 1 ≤ k → ∀ i, IsEmpty (Path (fun i j : Fin 10 => i < j) k i i) :=
    no_return (fun i : Fin 10 => i.1) fun _ _ h => h
  have hd : ∀ k, 1 ≤ k → ∀ i, IsEmpty (Path divArrow k i i) :=
    no_return (fun i : Fin 6 => i.1) (by decide)
  have c5 := count_of_inverse h5 (upB 5) (by decide +kernel) 0 4
  have c10 := count_of_inverse h10 (upB 10) (by decide +kernel) 0 9
  have cd := count_of_inverse hd divB (by decide +kernel) 0 5
  rw [show upB 5 0 4 = 8 by decide] at c5
  rw [show upB 10 0 9 = 256 by decide] at c10
  rw [show divB 0 5 = 8 by decide] at cd
  refine ⟨by exact_mod_cast c5, by exact_mod_cast c10, by exact_mod_cast cd, by norm_num,
    ?_, ⟨h5, h10, hd⟩, fun V _ _ arrow _ hno => (paths.1 V arrow hno).2⟩
  unfold IsPath
  decide

/-- The six arrows `1 → 2`, `1 → 3`, `2 → 3`, `2 → 4`, `3 → 4` and `4 → 1`. -/
def round (i j : Fin 4) : Prop :=
  (i, j) ∈ [((0 : Fin 4), (1 : Fin 4)), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0)]

instance : DecidableRel round := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

/-- The matrix of the six arrows, with real entries. -/
def roundA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if round i j then 1 else 0

theorem roundA_eq : roundA = !![0, 1, 1, 0; 0, 0, 1, 1; 0, 0, 0, 1; 1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [roundA, round]

/-- The inverse of `1 - A`. -/
noncomputable def roundB : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1/2, -1/2, -1, -3/2; -1, 0, -1, -1; -1/2, -1/2, 0, -1/2; -1/2, -1/2, -1, -1/2]

theorem roundB_inv : (1 - roundA) * roundB = 1 := by
  rw [roundA_eq, roundB]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-- Going round and round through all four points, a path with `4m + 3` steps from `1` to `4`. -/
def around (m : ℕ) : Path round (4 * m + 3) 0 3 :=
  ⟨fun t => ⟨t.1 % 4, Nat.mod_lt _ (by norm_num)⟩, by
    refine ⟨rfl, Fin.ext ?_, fun r => ?_⟩
    · change (4 * m + 3) % 4 = 3
      omega
    · have key : ∀ s : Fin 4, round s ⟨(s.1 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ := by decide
      have := key ⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩
      have e : (⟨(r.1 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) =
          ⟨(r.1 % 4 + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ := Fin.ext (by simp)
      change round _ ⟨(r.1 + 1) % 4, _⟩
      rw [e]
      exact this⟩

/-- `one-arrow-back`: no power of `A` is `0`, in particular not `A⁴`. The matrix `1 - A` with real
entries has the determinant `-2` and an inverse. The entry of the inverse in row `1` and column `4`
is `-3/2`. This is not the number of paths from `1` to `4`: there are infinitely many, and `-3/2` is
no natural number at all. There are paths of every length that begin
in `1`. -/
theorem one_arrow_back :
    roundA ^ 4 ≠ 0 ∧
    (∀ k : ℕ, roundA ^ k ≠ 0) ∧
    ((1 - roundA).det = -2 ∧ IsUnit (1 - roundA)) ∧
    (∀ B : Matrix (Fin 4) (Fin 4) ℝ, (1 - roundA) * B = 1 →
      B 0 3 = -3 / 2 ∧ ∀ n : ℕ, B 0 3 ≠ (n : ℝ)) ∧
    Infinite (AllPaths round 0 3) ∧
    (∀ k : ℕ, ∃ j, Nonempty (Path round k 0 j)) := by
  have hdet : roundA.det = -1 := by
    rw [roundA_eq]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hpow : ∀ k : ℕ, roundA ^ k ≠ 0 := fun k h => by
    have := congrArg Matrix.det h
    rw [Matrix.det_pow, hdet, Matrix.det_zero] at this
    exact pow_ne_zero k (by norm_num) this
  have hinv := roundB_inv
  refine ⟨hpow 4, hpow, ⟨?_, .of_mul_eq_one _ hinv⟩, fun B hB => ?_, ?_, fun k => ?_⟩
  · rw [roundA_eq, Matrix.det_succ_row_zero]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.one_apply]
    norm_num
  · have h : B = roundB :=
      (left_inv_eq_right_inv (mul_eq_one_comm.1 hinv) hB).symm
    have h1 : B 0 3 = -3 / 2 := by rw [h]; simp [roundB]
    refine ⟨h1, fun n hn => ?_⟩
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [← hn, h1] at this
    norm_num at this
  · refine Infinite.of_injective (fun m => (⟨4 * m + 3, around m⟩ : AllPaths round 0 3))
      fun m n h => ?_
    have := congrArg Sigma.fst h
    change 4 * m + 3 = 4 * n + 3 at this
    omega
  · let p := (around k).1
    refine ⟨_, ⟨fun t : Fin (k + 1) => p ⟨t.1, by omega⟩, rfl, rfl, fun r => ?_⟩⟩
    exact (around k).2.2.2 ⟨r.1, by omega⟩

/-- `does-it-stop`: for `6` with `12` hours the second power is `0` (and `1 - 6` has an inverse).
For `3` with `7` hours no power is `0`, and `(1 - 3) · 3 = 1`. For `4` with `9` hours no power is
`0`, and `1 - 4` has no inverse, since `(1 - 4) · 3 = 0`. Among the fractions no power of `3` is
`0`, and `(1 - 3) · (-1/2) = 1`. Among the integers no power of `3` is `0`, and `1 - 3` has no
inverse. -/
theorem does_it_stop :
    ((6 : ZMod 12) ^ 2 = 0 ∧ IsUnit (1 - 6 : ZMod 12)) ∧
    ((∀ n : ℕ, (3 : ZMod 7) ^ n ≠ 0) ∧ (1 - 3 : ZMod 7) * 3 = 1 ∧ IsUnit (1 - 3 : ZMod 7)) ∧
    ((∀ n : ℕ, (4 : ZMod 9) ^ n ≠ 0) ∧ (1 - 4 : ZMod 9) * 3 = 0 ∧ (3 : ZMod 9) ≠ 0 ∧
      ¬ IsUnit (1 - 4 : ZMod 9)) ∧
    ((∀ n : ℕ, (3 : ℚ) ^ n ≠ 0) ∧ (1 - 3 : ℚ) * (-1 / 2) = 1 ∧ IsUnit (1 - 3 : ℚ)) ∧
    ((∀ n : ℕ, (3 : ℤ) ^ n ≠ 0) ∧ ¬ IsUnit (1 - 3 : ℤ)) := by
  have unit_pow : ∀ {m : ℕ} (a b : ZMod m), (1 : ZMod m) ≠ 0 → a * b = 1 → ∀ n : ℕ, a ^ n ≠ 0 := by
    intro m a b h1 hab n h
    have := congrArg (· ^ n) hab
    simp only [mul_pow, h, zero_mul, one_pow] at this
    exact h1 this.symm
  refine ⟨⟨by decide, .of_mul_eq_one 7 (by decide)⟩,
    ⟨unit_pow 3 5 (by decide) (by decide), by decide, .of_mul_eq_one 3 (by decide)⟩,
    ⟨unit_pow 4 7 (by decide) (by decide), by decide, by decide, fun h => ?_⟩,
    ⟨fun n => pow_ne_zero n (by norm_num), by norm_num, by norm_num⟩,
    ⟨fun n => pow_ne_zero n (by norm_num), by decide⟩⟩
  have h1 : (1 - 4 : ZMod 9) * 3 = 0 := by decide
  exact absurd (h.mul_right_eq_zero.1 h1) (by decide)

/-! ### Divide by a series -/

section Series

open PowerSeries

/-- `which-have-inverses`: `1 + 5x`, `-1 + x` and `1 + x + 2x² + 3x³ + ⋯` have an inverse among the
power series with integer coefficients, and `2 + x` and `x + x²` have none. In general the constant
term has to be `1` or `-1`, and this is enough. With fractions as coefficients `2 + x` has an
inverse, which begins with `1/2`, and `x + x²` has none. -/
theorem which_have_inverses :
    IsUnit (1 + 5 * X : ℤ⟦X⟧) ∧ IsUnit (-1 + X : ℤ⟦X⟧) ∧ ¬ IsUnit (2 + X : ℤ⟦X⟧) ∧
    ¬ IsUnit (X + X ^ 2 : ℤ⟦X⟧) ∧
    IsUnit (PowerSeries.mk fun n => if n = 0 then 1 else (n : ℤ)) ∧
    (∀ f : ℤ⟦X⟧, IsUnit f ↔ constantCoeff f = 1 ∨ constantCoeff f = -1) ∧
    (∃ h : ℚ⟦X⟧, (2 + X) * h = 1 ∧ constantCoeff h = 1 / 2) ∧
    ¬ IsUnit (X + X ^ 2 : ℚ⟦X⟧) := by
  have key : ∀ f : ℤ⟦X⟧, IsUnit f ↔ constantCoeff f = 1 ∨ constantCoeff f = -1 := fun f => by
    rw [isUnit_iff_constantCoeff, Int.isUnit_iff]
  have two : constantCoeff (2 : ℤ⟦X⟧) = 2 := map_ofNat _ 2
  have two' : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat _ 2
  refine ⟨?_, ?_, ?_, ?_, ?_, key, ?_, ?_⟩
  · rw [key]; simp
  · rw [key]; simp
  · rw [key]; simp [two]
  · rw [key]; simp
  · rw [key, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
  · have hu : IsUnit (2 + X : ℚ⟦X⟧) := by
      rw [isUnit_iff_constantCoeff]; simp [two']
    obtain ⟨h, hh⟩ := hu.exists_right_inv
    refine ⟨h, hh, ?_⟩
    have := congrArg constantCoeff hh
    simp only [map_mul, map_add, two', constantCoeff_X, map_one] at this
    linarith
  · rw [isUnit_iff_constantCoeff]; simp

/-- The coefficients of a product with `1 + ax + bx²`. -/
theorem coeffs {R : Type*} [CommRing R] (a b : R) (c : ℕ → R) :
    coeff 0 ((1 + C a * X + C b * X ^ 2) * PowerSeries.mk c) = c 0 ∧
    coeff 1 ((1 + C a * X + C b * X ^ 2) * PowerSeries.mk c) = c 1 + a * c 0 ∧
    ∀ n, coeff (n + 2) ((1 + C a * X + C b * X ^ 2) * PowerSeries.mk c) =
      c (n + 2) + a * c (n + 1) + b * c n := by
  refine ⟨by simp, ?_, fun n => ?_⟩
  · rw [add_mul, add_mul, one_mul, sq, mul_assoc, mul_assoc, mul_assoc, map_add, map_add,
      coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul]
    simp
  · rw [add_mul, add_mul, one_mul, sq, mul_assoc, mul_assoc, mul_assoc, map_add, map_add,
      coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_mk, coeff_mk, coeff_mk]

/-- `period-six`: over every commutative ring `1 - x + x²` has an inverse, and if
`c 0 + c 1 x + c 2 x² + ⋯` is the inverse, then `c 3 = -1`, `c 6 = 1` and `c 100 = -1`. The sequence
begins with `1, 1, 0, -1, -1, 0`, satisfies `c (n + 2) = c (n + 1) - c n`, and repeats after six
places. Also `(1 + x)(1 - x + x²) = 1 + x³`, and the inverse is `1 + x` times `1 - x³ + x⁶ - ⋯`. -/
theorem period_six (R : Type*) [CommRing R] :
    IsUnit (1 - X + X ^ 2 : R⟦X⟧) ∧
    (∀ c : ℕ → R, (1 - X + X ^ 2) * PowerSeries.mk c = 1 →
      (c 3 = -1 ∧ c 6 = 1 ∧ c 100 = -1) ∧
      (c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 0 ∧ c 4 = -1 ∧ c 5 = 0) ∧
      (∀ n, c (n + 2) = c (n + 1) - c n) ∧ (∀ n, c (n + 6) = c n) ∧
      PowerSeries.mk c =
        (1 + X) * PowerSeries.mk fun n => if 3 ∣ n then (-1) ^ (n / 3) else 0) ∧
    (1 + X) * (1 - X + X ^ 2 : R⟦X⟧) = 1 + X ^ 3 := by
  have hf : (1 + X) * (1 - X + X ^ 2 : R⟦X⟧) = 1 + X ^ 3 := by ring
  refine ⟨by rw [isUnit_iff_constantCoeff]; simp, fun c h => ?_, hf⟩
  have e : (1 - X + X ^ 2 : R⟦X⟧) = 1 + C (-1) * X + C 1 * X ^ 2 := by
    simp only [map_neg, map_one]; ring
  have h' := h
  rw [e] at h'
  obtain ⟨e0, e1, e2⟩ := coeffs (-1) 1 c
  rw [h'] at e0 e1 e2
  have h0 : c 0 = 1 := by simpa using e0.symm
  have h1 : c 1 = 1 := by
    rw [coeff_one, ite_eq_right one_ne_zero, h0] at e1
    linear_combination -e1
  have hr : ∀ n, c (n + 2) = c (n + 1) - c n := fun n => by
    have := e2 n
    rw [coeff_one, ite_eq_right (by omega)] at this
    linear_combination -this
  have h3 : ∀ n, c (n + 3) = -c n := fun n => by
    rw [hr (n + 1), hr n]; ring
  have h6 : ∀ n, c (n + 6) = c n := fun n => by
    rw [h3 (n + 3), h3 n, neg_neg]
  have hp : ∀ m n, c (n + 6 * m) = c n := fun m => by
    induction m with
    | zero => intro n; rfl
    | succ m ih => intro n; rw [show n + 6 * (m + 1) = n + 6 * m + 6 by ring, h6, ih]
  have h2 : c 2 = 0 := by rw [hr 0, h0, h1, sub_self]
  have h4 : c 4 = -1 := by rw [h3 1, h1]
  refine ⟨⟨by rw [h3 0, h0], by rw [h6 0, h0], by rw [hp 16 4, h4]⟩,
    ⟨h0, h1, h2, h4, by rw [h3 2, h2, neg_zero]⟩, hr, h6, ?_⟩
  have hs : (1 + X ^ 3 : R⟦X⟧) *
      PowerSeries.mk (fun n => if 3 ∣ n then (-1) ^ (n / 3) else 0) = 1 := by
    ext n
    rw [add_mul, one_mul, map_add, coeff_X_pow_mul', coeff_mk, coeff_one]
    by_cases hn : 3 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [ite_eq_left hn, coeff_mk, Nat.add_sub_cancel, ite_eq_right (by omega : ¬ m + 3 = 0),
        Nat.add_div_right m (by norm_num)]
      by_cases hm : 3 ∣ m
      · rw [ite_eq_left hm, ite_eq_left (by omega), pow_succ]; ring
      · rw [ite_eq_right hm, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right hn, add_zero]
      have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
  have hs' : (1 - X + X ^ 2 : R⟦X⟧) * ((1 + X) *
      PowerSeries.mk (fun n => if 3 ∣ n then (-1) ^ (n / 3) else 0)) = 1 := by
    rw [← mul_assoc, mul_comm (1 - X + X ^ 2 : R⟦X⟧), hf, hs]
  exact left_inv_eq_right_inv (by rw [mul_comm]; exact h) hs'

/-- `rule-to-fraction`: the real sequence with `c 0 = 1`, `c 1 = 4` and
`c (n + 2) = 2 c (n + 1) + 3 c n` has the series `(1 + 2x) / (1 - 2x - 3x²)`, and it is none of the
other three quotients. Both denominators have an inverse, so that the quotients have a meaning. In
the product with `1 - 2x - 3x²` stands `1` at the place `1`, `2` at the place `x`, and `0` at every
further place. The three wrong quotients have the coefficients `2`, `6` and `0` at the place `x`,
and `c 1 = 4`. -/
theorem rule_to_fraction (c : ℕ → ℝ) (h0 : c 0 = 1) (h1 : c 1 = 4)
    (hr : ∀ n, c (n + 2) = 2 * c (n + 1) + 3 * c n) :
    PowerSeries.mk c = (1 + 2 * X) * (1 - 2 * X - 3 * X ^ 2)⁻¹ ∧
    PowerSeries.mk c ≠ 1 * (1 - 2 * X - 3 * X ^ 2)⁻¹ ∧
    PowerSeries.mk c ≠ (1 + 4 * X) * (1 - 2 * X - 3 * X ^ 2)⁻¹ ∧
    PowerSeries.mk c ≠ (1 + 2 * X) * (1 + 2 * X + 3 * X ^ 2)⁻¹ ∧
    (IsUnit (1 - 2 * X - 3 * X ^ 2 : ℝ⟦X⟧) ∧ IsUnit (1 + 2 * X + 3 * X ^ 2 : ℝ⟦X⟧)) ∧
    (coeff 0 ((1 - 2 * X - 3 * X ^ 2) * PowerSeries.mk c) = 1 ∧
      coeff 1 ((1 - 2 * X - 3 * X ^ 2) * PowerSeries.mk c) = 2 ∧
      ∀ n, coeff (n + 2) ((1 - 2 * X - 3 * X ^ 2) * PowerSeries.mk c) = 0) ∧
    (coeff 1 (1 * (1 - 2 * X - 3 * X ^ 2 : ℝ⟦X⟧)⁻¹) = 2 ∧
      coeff 1 ((1 + 4 * X) * (1 - 2 * X - 3 * X ^ 2 : ℝ⟦X⟧)⁻¹) = 6 ∧
      coeff 1 ((1 + 2 * X) * (1 + 2 * X + 3 * X ^ 2 : ℝ⟦X⟧)⁻¹) = 0) := by
  have c2 : (C 2 : ℝ⟦X⟧) = 2 := map_ofNat _ 2
  have c3 : (C 3 : ℝ⟦X⟧) = 3 := map_ofNat _ 3
  have c4 : (C 4 : ℝ⟦X⟧) = 4 := map_ofNat _ 4
  have q1 : (1 - 2 * X - 3 * X ^ 2 : ℝ⟦X⟧) = 1 + C (-2) * X + C (-3) * X ^ 2 := by
    simp only [map_neg, c2, c3]; ring
  have q2 : (1 + 2 * X + 3 * X ^ 2 : ℝ⟦X⟧) = 1 + C 2 * X + C 3 * X ^ 2 := by rw [c2, c3]
  have k : ∀ a b : ℝ, constantCoeff (1 + C a * X + C b * X ^ 2 : ℝ⟦X⟧) = 1 := fun a b => by simp
  -- the coefficient at `x` of a quotient `(1 + tx) / (1 + ax + bx²)`
  have quot : ∀ t a b : ℝ,
      coeff 1 ((1 + C t * X) * (1 + C a * X + C b * X ^ 2 : ℝ⟦X⟧)⁻¹) = t - a := fun t a b => by
    have hm := PowerSeries.mul_inv_cancel (1 + C a * X + C b * X ^ 2 : ℝ⟦X⟧)
      (by rw [k]; exact one_ne_zero)
    set g := (1 + C a * X + C b * X ^ 2 : ℝ⟦X⟧)⁻¹
    have hg : g = PowerSeries.mk fun n => coeff n g := by ext n; rw [coeff_mk]
    obtain ⟨e0, e1, -⟩ := coeffs a b fun n => coeff n g
    rw [← hg, hm] at e0 e1
    rw [coeff_one, ite_eq_left rfl] at e0
    rw [coeff_one, ite_eq_right one_ne_zero, ← e0] at e1
    rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul, ← e0]
    linarith
  have w1 : coeff 1 (1 * (1 - 2 * X - 3 * X ^ 2 : ℝ⟦X⟧)⁻¹) = 2 := by
    have := quot 0 (-2) (-3)
    rw [map_zero, zero_mul, add_zero, ← q1] at this
    rw [this]; norm_num
  have w2 : coeff 1 ((1 + 4 * X) * (1 - 2 * X - 3 * X ^ 2 : ℝ⟦X⟧)⁻¹) = 6 := by
    have := quot 4 (-2) (-3)
    rw [c4, ← q1] at this
    rw [this]; norm_num
  have w3 : coeff 1 ((1 + 2 * X) * (1 + 2 * X + 3 * X ^ 2 : ℝ⟦X⟧)⁻¹) = 0 := by
    have := quot 2 2 3
    rw [← q2, c2] at this
    rw [this]; norm_num
  have m1 : coeff 1 (PowerSeries.mk c) = 4 := by rw [coeff_mk, h1]
  obtain ⟨e0, e1, e2⟩ := coeffs (-2) (-3) c
  rw [← q1] at e0 e1 e2
  have p0 := e0.trans h0
  have p1 : coeff 1 ((1 - 2 * X - 3 * X ^ 2) * PowerSeries.mk c) = 2 := by
    rw [e1, h0, h1]; norm_num
  have p2 : ∀ n, coeff (n + 2) ((1 - 2 * X - 3 * X ^ 2) * PowerSeries.mk c) = 0 := fun n => by
    rw [e2, hr]; ring
  have hk : constantCoeff (1 - 2 * X - 3 * X ^ 2 : ℝ⟦X⟧) ≠ 0 := by
    rw [q1, k]; exact one_ne_zero
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_, ⟨?_, ?_⟩, ⟨p0, p1, p2⟩, w1, w2, w3⟩
  · rw [PowerSeries.eq_mul_inv_iff_mul_eq hk, mul_comm]
    ext n
    rcases n with _ | _ | n
    · rw [p0, ← c2]; simp
    · rw [p1, ← c2, map_add, coeff_C_mul]; simp [coeff_one]
    · rw [p2, ← c2, map_add, coeff_C_mul, coeff_one, coeff_X]; simp
  · rw [h, w1] at m1; norm_num at m1
  · rw [h, w2] at m1; norm_num at m1
  · rw [h, w3] at m1; norm_num at m1
  · rw [q1, isUnit_iff_constantCoeff, k]; exact isUnit_one
  · rw [q2, isUnit_iff_constantCoeff, k]; exact isUnit_one

end Series

end Arche.Drills.Items.ASumThatStops

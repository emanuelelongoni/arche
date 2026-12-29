import Arche.Lessons.Diophantine.SquarePlus
import Arche.Lessons.EllipticCurves.Torsion

namespace Arche.Lessons.Astra.NtEllipticNumbers1.CubeMinusTwo

open WeierstrassCurve Affine
open Arche.Lessons.EllipticCurves

abbrev curve : Affine ℚ := TwoTorsion.E ((0 : ℤ) : ℚ) ((-2 : ℤ) : ℚ)

theorem integer_solutions (x y : ℤ) :
    y ^ 2 = x ^ 3 - 2 ↔ x = 3 ∧ (y = 5 ∨ y = -5) := by
  rw [← Arche.Lessons.Diophantine.SquarePlus.squarePlus.2 x y]
  omega

theorem tangent_values :
    4 * (0 : ℚ) ^ 3 + 27 * (-2) ^ 2 = 108 ∧ (108 : ℚ) ≠ 0 ∧
    3 * (3 : ℚ) ^ 2 / (2 * 5) = 27 / 10 ∧
    (27 / 10 : ℚ) ^ 2 - 3 - 3 = 129 / 100 ∧
    5 + (27 / 10 : ℚ) * (129 / 100 - 3) = 383 / 1000 ∧
    (129 : ℤ) ^ 3 - 2 * 100 ^ 3 = 146689 ∧ (383 : ℤ) ^ 2 = 146689 := by
  norm_num

theorem p_on : curve.Nonsingular 3 5 := by
  norm_num [curve, TwoTorsion.E, nonsingular_iff, equation_iff]

theorem double_on : curve.Nonsingular (129 / 100) (-(383 / 1000)) := by
  norm_num [curve, TwoTorsion.E, nonsingular_iff, equation_iff]

noncomputable def P : curve.Point := Point.some 3 5 p_on

theorem double_coordinates : (2 : ℕ) • P = Point.some (129 / 100) (-(383 / 1000)) double_on := by
  rw [two_nsmul, P]
  obtain ⟨H, coordinates⟩ := TwoTorsion.chord p_on p_on (by norm_num)
  simp only [ite_true, Int.cast_zero, add_zero] at H coordinates
  refine coordinates.trans ?_
  rw [Point.some.injEq]
  constructor <;> norm_num

theorem double_noninteger :
    (¬ ∃ z : ℤ, (129 / 100 : ℚ) = z) ∧ (¬ ∃ z : ℤ, (-(383 / 1000) : ℚ) = z) := by
  constructor
  · rintro ⟨z, equal⟩
    have h : 100 * z = (129 : ℤ) := by
      exact_mod_cast (show (100 : ℚ) * (z : ℚ) = 129 by linarith)
    omega
  · rintro ⟨z, equal⟩
    have h : 1000 * z = (-383 : ℤ) := by
      exact_mod_cast (show (1000 : ℚ) * (z : ℚ) = -383 by linarith)
    omega

theorem double_infinite_order : ¬ IsOfFinAddOrder ((2 : ℕ) • P) := by
  intro finite
  rw [double_coordinates] at finite
  obtain ⟨z, _, hx, _⟩ := Torsion.integers (a := 0) (b := -2) double_on finite
  exact double_noninteger.1 ⟨z, hx⟩

theorem p_infinite_order : ¬ IsOfFinAddOrder P := by
  intro finite
  apply double_infinite_order
  rw [two_nsmul]
  exact finite.add finite

theorem multiples_distinct : Function.Injective (fun n : ℕ => n • P) :=
  injective_nsmul_iff_not_isOfFinAddOrder.mpr p_infinite_order

theorem powers_of_two_distinct : Function.Injective (fun n : ℕ => ((2 : ℕ) ^ n) • P) :=
  multiples_distinct.comp (Nat.pow_right_injective (by decide))

private theorem multiple_nonzero {n : ℕ} (hn : 0 < n) : n • P ≠ 0 := by
  intro zero
  have same := multiples_distinct (show n • P = (0 : ℕ) • P by simpa using zero)
  omega

private theorem multiple_has_coordinates (n : ℕ) (hn : 0 < n) :
    ∃ x y : ℚ, ∃ h : curve.Nonsingular x y, n • P = Point.some x y h := by
  cases h : n • P with
  | zero => exact (multiple_nonzero hn h).elim
  | some x y hxy => exact ⟨x, y, hxy, rfl⟩

theorem rational_solutions_infinite :
    Infinite {xy : ℚ × ℚ // xy.2 ^ 2 = xy.1 ^ 3 - 2} := by
  choose x y nonsingular identify using
    fun n : ℕ => multiple_has_coordinates (n + 1) (by omega)
  let pair (n : ℕ) : {xy : ℚ × ℚ // xy.2 ^ 2 = xy.1 ^ 3 - 2} :=
    ⟨(x n, y n), by simpa [curve, sub_eq_add_neg] using (TwoTorsion.eqn.mp (nonsingular n).1)⟩
  apply Infinite.of_injective pair
  intro i j same
  have hx : x i = x j := congrArg (fun xy => xy.val.1) same
  have hy : y i = y j := congrArg (fun xy => xy.val.2) same
  have h := multiples_distinct (show (i + 1) • P = (j + 1) • P from by
    rw [identify i, identify j, Point.some.injEq]
    exact ⟨hx, hy⟩)
  omega

theorem tangent_at_multiple (n : ℕ) (hn : 0 < n) :
    ∃ x y : ℚ, ∃ h : curve.Nonsingular x y,
      y ≠ 0 ∧ n • P = Point.some x y h ∧
      let m := (3 * x ^ 2) / (2 * y)
      let u := m ^ 2 - x - x
      let v := y + m * (u - x)
      ∃ _hu : curve.Nonsingular u v, ∃ hd : curve.Nonsingular u (-v),
        (2 * n) • P = Point.some u (-v) hd := by
  obtain ⟨x, y, h, point⟩ := multiple_has_coordinates n hn
  have hy : y ≠ 0 := by
    intro hy
    apply multiple_nonzero (n := 2 * n) (by omega)
    rw [Nat.mul_comm 2 n, mul_nsmul, two_nsmul, point]
    exact (TwoTorsion.self two_ne_zero h).2 hy
  have hnOpp : ¬ (x = x ∧ y = -y) := by
    rintro ⟨-, hneg⟩
    exact hy (by linarith)
  obtain ⟨hd, tangent⟩ := TwoTorsion.chord h h hnOpp
  simp only [ite_true, Int.cast_zero, add_zero] at hd tangent
  obtain ⟨hu, _⟩ := Line.negate hd
  refine ⟨x, y, h, hy, point, ?_⟩
  dsimp only
  simp only [neg_neg, add_comm y] at hu ⊢
  refine ⟨hu, hd, ?_⟩
  rw [Nat.mul_comm 2 n, mul_nsmul, two_nsmul, point]
  exact tangent

noncomputable def tangentIteration : ℕ → curve.Point
  | 0 => P
  | n + 1 => -(tangentIteration n + tangentIteration n)

theorem tangent_iteration_sign (n : ℕ) :
    tangentIteration n = ((2 : ℕ) ^ n) • P ∨
    tangentIteration n = -(((2 : ℕ) ^ n) • P) := by
  induction n with
  | zero => exact Or.inl (by simp [tangentIteration])
  | succ n ih =>
    have double : ((2 : ℕ) ^ (n + 1)) • P =
        ((2 : ℕ) ^ n) • P + ((2 : ℕ) ^ n) • P := by
      rw [pow_succ, mul_nsmul, two_nsmul]
    rcases ih with equal | equal
    · exact Or.inr (by rw [tangentIteration, equal, double])
    · exact Or.inl (by rw [tangentIteration, equal, double, ← neg_add, neg_neg])

theorem example_claims :
    (∀ x y : ℤ, y ^ 2 = x ^ 3 - 2 ↔ x = 3 ∧ (y = 5 ∨ y = -5)) ∧
    (4 * (0 : ℚ) ^ 3 + 27 * (-2) ^ 2 = 108 ∧ (108 : ℚ) ≠ 0 ∧
      3 * (3 : ℚ) ^ 2 / (2 * 5) = 27 / 10 ∧
      (27 / 10 : ℚ) ^ 2 - 3 - 3 = 129 / 100 ∧
      5 + (27 / 10 : ℚ) * (129 / 100 - 3) = 383 / 1000 ∧
      (129 : ℤ) ^ 3 - 2 * 100 ^ 3 = 146689 ∧ (383 : ℤ) ^ 2 = 146689) ∧
    (2 : ℕ) • P = Point.some (129 / 100) (-(383 / 1000)) double_on ∧
    ((¬ ∃ z : ℤ, (129 / 100 : ℚ) = z) ∧ (¬ ∃ z : ℤ, (-(383 / 1000) : ℚ) = z)) ∧
    ¬ IsOfFinAddOrder ((2 : ℕ) • P) ∧ ¬ IsOfFinAddOrder P ∧
    Function.Injective (fun n : ℕ => n • P) ∧
    Function.Injective (fun n : ℕ => ((2 : ℕ) ^ n) • P) ∧
    Infinite {xy : ℚ × ℚ // xy.2 ^ 2 = xy.1 ^ 3 - 2} ∧
    (∀ n : ℕ, tangentIteration n = ((2 : ℕ) ^ n) • P ∨
      tangentIteration n = -(((2 : ℕ) ^ n) • P)) ∧
    ∀ n : ℕ, 0 < n →
      ∃ x y : ℚ, ∃ h : curve.Nonsingular x y,
        y ≠ 0 ∧ n • P = Point.some x y h ∧
        let m := (3 * x ^ 2) / (2 * y)
        let u := m ^ 2 - x - x
        let v := y + m * (u - x)
        ∃ _hu : curve.Nonsingular u v, ∃ hd : curve.Nonsingular u (-v),
          (2 * n) • P = Point.some u (-v) hd :=
  ⟨integer_solutions, tangent_values, double_coordinates, double_noninteger, double_infinite_order, p_infinite_order,
    multiples_distinct, powers_of_two_distinct, rational_solutions_infinite,
    tangent_iteration_sign, tangent_at_multiple⟩

end Arche.Lessons.Astra.NtEllipticNumbers1.CubeMinusTwo

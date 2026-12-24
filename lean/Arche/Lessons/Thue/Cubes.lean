import Arche.Lessons.Thue.ThueEquation
import Arche.Lessons.Approximation.Liouville
import Mathlib.NumberTheory.Real.Irrational

/-!
# How close can a cube be to twice a cube?
-/

namespace Arche.Lessons.Thue.Cubes

open Reduction ThueEquation

/-- The coefficients of the form `x³ - 2y³`. -/
def coeffs : ℕ → ℤ
  | 0 => -2
  | 3 => 1
  | _ => 0

lemma formValue_cubes (x y : ℤ) : formValue 3 coeffs x y = x ^ 3 - 2 * y ^ 3 := by
  simp [formValue, Finset.sum_range_succ, coeffs]
  ring

lemma atOne_cubes : atOne 3 coeffs = Polynomial.X ^ 3 - Polynomial.C 2 := by
  rw [show (Polynomial.C 2 : Polynomial ℚ) = 2 from rfl]
  simp [atOne, Finset.sum_range_succ, coeffs]
  ring

/-- `t³ - 2` has no rational zero. -/
lemma no_zero (r : ℚ) : r ^ 3 ≠ 2 := by
  intro h
  refine irrational_nrt_of_notint_nrt (x := (r : ℝ)) 3 2 (by exact_mod_cast h) ?_ (by norm_num)
    ⟨r, rfl⟩
  rintro ⟨y, hy⟩
  have h1 : y ^ 3 = 2 := by
    have : (r : ℝ) ^ 3 = 2 := by exact_mod_cast h
    rw [hy] at this
    exact_mod_cast this
  rcases le_or_gt y 1 with h2 | h2
  · nlinarith [sq_nonneg y, sq_nonneg (y + 1)]
  · nlinarith [sq_nonneg y, mul_self_nonneg (y - 2)]

/-- The form `x³ - 2y³` is irreducible over `ℚ`. -/
theorem irreducible_cubes : Irreducible (form 3 coeffs) := by
  refine irreducible_form (by norm_num) (by decide) ?_
  have hdeg : (atOne 3 coeffs).natDegree = 3 := natDegree_atOne (by decide)
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  have h1 := (Polynomial.mem_roots'.mp hr).2
  rw [Polynomial.IsRoot, atOne_cubes] at h1
  exact no_zero r (by simpa [sub_eq_zero] using h1)

/-- Part (a). -/
theorem finitely_many (M : ℝ) :
    {s : ℤ × ℤ | |((s.1 ^ 3 - 2 * s.2 ^ 3 : ℤ) : ℝ)| ≤ M}.Finite := by
  refine ((Finset.finite_toSet (Finset.Icc (-⌊M⌋) ⌊M⌋)).biUnion fun m _ =>
    (thue_equation le_rfl irreducible_cubes m).1).subset ?_
  intro s hs
  have h1 : |s.1 ^ 3 - 2 * s.2 ^ 3| ≤ ⌊M⌋ := Int.le_floor.mpr (by
    rw [Int.cast_abs]; exact hs)
  simp only [Set.mem_iUnion]
  exact ⟨s.1 ^ 3 - 2 * s.2 ^ 3, by simpa using abs_le.mp h1, formValue_cubes _ _⟩

/-- The real cube root of two. -/
noncomputable def θ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

lemma θ_pos : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _

lemma θ_cube : θ ^ 3 = 2 := by
  rw [θ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma θ_zero : Polynomial.aeval θ (atOne 3 coeffs) = 0 := by
  simp [atOne_cubes, θ_cube]

/-- Step 2: the factorisation, whose second factor is at least `y²`. -/
theorem factor (x y : ℝ) : y ^ 2 * |x - θ * y| ≤ |x ^ 3 - 2 * y ^ 3| := by
  have h1 : x ^ 3 - 2 * y ^ 3 = (x - θ * y) * (x ^ 2 + θ * x * y + θ ^ 2 * y ^ 2) := by
    rw [← θ_cube]; ring
  have h2 : x ^ 2 + θ * x * y + θ ^ 2 * y ^ 2 =
      (x + θ / 2 * y) ^ 2 + 3 / 4 * θ ^ 2 * y ^ 2 := by ring
  have h3 : 1 < 3 / 4 * θ ^ 2 := by
    have h4 : (4 / 3 : ℝ) ^ 3 < (θ ^ 2) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul, θ_cube]; norm_num
    have := lt_of_pow_lt_pow_left₀ 3 (by positivity) h4
    linarith
  have h5 : y ^ 2 ≤ x ^ 2 + θ * x * y + θ ^ 2 * y ^ 2 := by
    rw [h2]; nlinarith [sq_nonneg (x + θ / 2 * y), sq_nonneg y]
  rw [h1, abs_mul, mul_comm, abs_of_nonneg ((sq_nonneg y).trans h5)]
  exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)

/-- Step 3 for a general exponent: an inequality for `θ` with the exponent `κ` gives one for the
form with the exponent `3 - κ`. -/
theorem from_approximation {κ c : ℝ}
    (h : ∀ p q : ℤ, 1 ≤ q → c / (q : ℝ) ^ κ ≤ |θ - p / q|) (x y : ℤ) (hy : y ≠ 0) :
    c * |(y : ℝ)| ^ (3 - κ) ≤ |((x ^ 3 - 2 * y ^ 3 : ℤ) : ℝ)| := by
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
  have hy0 : 0 < |(y : ℝ)| := abs_pos.mpr hy'
  have h1 := h (x * y.sign) |y| (Int.one_le_abs hy)
  rw [div_abs x hy, Int.cast_abs] at h1
  have h2 : |(x : ℝ) - θ * y| = |θ - x / y| * |(y : ℝ)| := by
    rw [← abs_mul, abs_sub_comm]; congr 1; field_simp
  calc c * |(y : ℝ)| ^ (3 - κ) = |(y : ℝ)| ^ 2 * (c / |(y : ℝ)| ^ κ * |(y : ℝ)|) := by
        rw [Real.rpow_sub hy0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    _ ≤ |(y : ℝ)| ^ 2 * (|θ - x / y| * |(y : ℝ)|) := by gcongr
    _ = (y : ℝ) ^ 2 * |(x : ℝ) - θ * y| := by rw [h2, sq_abs]
    _ ≤ _ := by exact_mod_cast factor x y

/-- Part (b), with Thue's theorem for the exponent `5/2 + ε`. -/
theorem thue_bound {ε : ℝ} (hε : 0 < ε) (_hε' : ε < 1 / 2) : ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, y ≠ 0 →
    c * |(y : ℝ)| ^ (1 / 2 - ε) ≤ |((x ^ 3 - 2 * y ^ 3 : ℤ) : ℝ)| := by
  obtain ⟨c, hc, h⟩ := approximation le_rfl irreducible_cubes θ_zero (κ := 5 / 2 + ε)
    (by norm_num; linarith)
  refine ⟨c, hc, fun x y hy => ?_⟩
  have := from_approximation h x y hy
  rwa [show (3 : ℝ) - (5 / 2 + ε) = 1 / 2 - ε by ring] at this

/-- Part (c). Liouville's inequality has the exponent `3`, so it gives the exponent `3 - 3 = 0`. -/
theorem liouville_bound : ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, y ≠ 0 →
    c ≤ |((x ^ 3 - 2 * y ^ 3 : ℤ) : ℝ)| := by
  obtain ⟨halg, hdeg⟩ := degree_zero le_rfl irreducible_cubes θ_zero
  obtain ⟨c, hc, h⟩ := Approximation.Liouville.algebraicBound halg (by omega)
  rw [hdeg] at h
  refine ⟨c, hc, fun x y hy => ?_⟩
  have := from_approximation (κ := 3) (c := c) (fun p q hq => by
    have := h p q hq
    rwa [← Real.rpow_natCast] at this) x y hy
  rwa [sub_self, Real.rpow_zero, mul_one] at this

/-- The inequality in (c) is clear anyway: the number is an integer different from zero. -/
theorem trivial_bound (x y : ℤ) (hy : y ≠ 0) : 1 ≤ |x ^ 3 - 2 * y ^ 3| := by
  refine Int.one_le_abs fun h => hy ?_
  exact (value_zero le_rfl irreducible_cubes ((formValue_cubes x y).trans h)).2

/-- x.nt.thue.cubes.solution. Parts (a), (b) and (c); the last line of (c) is the trivial proof. -/
theorem cubes :
    (∀ M : ℝ, {s : ℤ × ℤ | |((s.1 ^ 3 - 2 * s.2 ^ 3 : ℤ) : ℝ)| ≤ M}.Finite) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, y ≠ 0 →
      c * |(y : ℝ)| ^ (1 / 2 - ε) ≤ |((x ^ 3 - 2 * y ^ 3 : ℤ) : ℝ)|) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, y ≠ 0 → c ≤ |((x ^ 3 - 2 * y ^ 3 : ℤ) : ℝ)|) ∧
    ∀ x y : ℤ, y ≠ 0 → 1 ≤ |x ^ 3 - 2 * y ^ 3| :=
  ⟨finitely_many, fun _ => thue_bound, liouville_bound, trivial_bound⟩

end Arche.Lessons.Thue.Cubes

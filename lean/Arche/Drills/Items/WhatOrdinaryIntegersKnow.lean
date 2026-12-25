import Mathlib
import Arche.Lessons.First.W8Whole.NormExamples
import Arche.Drills.Items.WhichNumbersAreWhole

/-! Certificates for the fixed drills of `dev.nt.whole.norm.what-ordinary-integers-know`.

`IsIntegral ℤ z` is what the drills call *whole* (`WhichNumbersAreWhole.whole_def`).
`Algebra.norm ℚ α` and `Algebra.trace ℚ K α` are the determinant and the trace of the map `x ↦ α x` of
`K` over `ℚ` (`norm_def`). `ℚ⟮a⟯` is the field `ℚ(a)`, and `gen ℚ a` is the number `a` as an element of
it. `√` is the real square root. -/

set_option autoImplicit false

namespace Arche.Drills.Items.WhatOrdinaryIntegersKnow

open Polynomial IntermediateField Module
open IntermediateField.AdjoinSimple (gen)
open Arche.Drills.Items.WhichNumbersAreWhole (quad_whole not_rat sq_root)
open Arche.Lessons.First.W7Extensions.Multiplication (mat)

/-- Norm and trace are the determinant and the trace of the multiplication by `α`, and so of its
matrix in any basis. -/
theorem norm_def {K L : Type*} [Field K] [Field L] [Algebra K L] (α : L) :
    Algebra.norm K α = LinearMap.det (LinearMap.mulLeft K α) ∧
    Algebra.trace K L α = LinearMap.trace K L (LinearMap.mulLeft K α) ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K L),
      Algebra.norm K α = (mat b α).det ∧ Algebra.trace K L α = (mat b α).trace :=
  ⟨rfl, rfl, fun b => ⟨(LinearMap.det_toMatrix b _).symm, LinearMap.trace_eq_matrix_trace K b _⟩⟩

/-! ### Square roots -/

/-- A natural number with an irrational square root is not the square of a rational number. -/
theorem not_sq {n : ℕ} (h : Irrational √(n : ℝ)) (r : ℚ) : r ^ 2 ≠ n := by
  intro e
  have e' : (r : ℝ) ^ 2 = n := by exact_mod_cast congrArg (Rat.cast (K := ℝ)) e
  exact h ⟨|r|, by rw [← e', Real.sqrt_sq_eq_abs, Rat.cast_abs]⟩

section Quadratic
variable {E : Type*} [Field E] [CharZero E]

/-- The minimal polynomial of a square root of `d`. -/
theorem sqrt_minpoly {a : E} {d : ℚ} (ha : a ^ 2 = d) (hd : ∀ r : ℚ, r ^ 2 ≠ d) :
    minpoly ℚ a = X ^ 2 - C d :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C_of_prime Nat.prime_two hd)
    (by simp [ha]) (monic_X_pow_sub_C d two_ne_zero)).symm

theorem sqrt_integral {a : E} {d : ℚ} (ha : a ^ 2 = d) : IsIntegral ℚ a :=
  ⟨X ^ 2 - C d, monic_X_pow_sub_C d two_ne_zero, by simp [ha]⟩

/-- The numbers `1, a` are a basis of `ℚ(a)`. -/
theorem sqrt_basis {a : E} {d : ℚ} (ha : a ^ 2 = d) (hd : ∀ r : ℚ, r ^ 2 ≠ d) :
    ∃ b : Basis (Fin 2) ℚ ℚ⟮a⟯, b 0 = 1 ∧ b 1 = gen ℚ a := by
  have deg : (minpoly ℚ a).natDegree = 2 := by rw [sqrt_minpoly ha hd, natDegree_X_pow_sub_C]
  let b : Basis (Fin 2) ℚ ℚ⟮a⟯ :=
    (adjoin.powerBasis (sqrt_integral ha)).basis.reindex (finCongr deg)
  have hb (i : Fin 2) : b i = gen ℚ a ^ (i : ℕ) := by
    simp [b, adjoin.powerBasis_gen]
    rfl
  exact ⟨b, by simp [hb], by simp [hb]⟩

/-- The matrix of the multiplication by `x + y s` in a basis `1, s`, where `s² = d`. -/
theorem quad_mat (b : Basis (Fin 2) ℚ E) {s : E} {d : ℚ} (hs : s ^ 2 = d) (h0 : b 0 = 1)
    (h1 : b 1 = s) (x y : ℚ) : mat b ((x : E) + y * s) = !![x, d * y; y, x] := by
  have coord (u v : ℚ) (k : Fin 2) : b.repr ((u : E) + v * s) k = ![u, v] k := by
    have : (u : E) + v * s = ∑ k, ![u, v] k • b k := by
      simp [Fin.sum_univ_two, h0, h1, Rat.smul_def]
    rw [this, Basis.repr_sum_self]
  apply Matrix.ext
  intro k j
  rw [mat, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  fin_cases j
  · change b.repr (_ * b 0) k = _
    rw [h0, mul_one, coord]; fin_cases k <;> rfl
  · change b.repr (_ * b 1) k = _
    have : ((x : E) + y * s) * s = ((d * y : ℚ) : E) + x * s := by
      push_cast; linear_combination (y : E) * hs
    rw [h1, this, coord]; fin_cases k <;> rfl

theorem gen_sq {a : E} {d : ℚ} (ha : a ^ 2 = d) : gen ℚ a ^ 2 = d :=
  Subtype.ext (by simpa using ha)

/-- In `ℚ(a)` with `a² = d` the number `x + y a` has the norm `x² - d y²` and the trace `2x`. -/
theorem quad_norm {a : E} {d : ℚ} (ha : a ^ 2 = d) (hd : ∀ r : ℚ, r ^ 2 ≠ d) (x y : ℚ) :
    Algebra.norm ℚ ((x : ℚ⟮a⟯) + y * gen ℚ a) = x ^ 2 - d * y ^ 2 ∧
    Algebra.trace ℚ ℚ⟮a⟯ ((x : ℚ⟮a⟯) + y * gen ℚ a) = 2 * x := by
  obtain ⟨b, h0, h1⟩ := sqrt_basis ha hd
  have h := (norm_def (K := ℚ) ((x : ℚ⟮a⟯) + y * gen ℚ a)).2.2 b
  rw [h.1, h.2, quad_mat b (gen_sq ha) h0 h1, Matrix.det_fin_two_of, Matrix.trace_fin_two_of]
  constructor <;> ring

end Quadratic

theorem s2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem s3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem s5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem s6 : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
theorem i2 : Irrational √(2 : ℝ) := by exact_mod_cast Nat.prime_two.irrational_sqrt
theorem i3 : Irrational √(3 : ℝ) := by exact_mod_cast Nat.prime_three.irrational_sqrt
theorem i5 : Irrational √(5 : ℝ) := by exact_mod_cast Nat.prime_five.irrational_sqrt
theorem i6 : Irrational √(6 : ℝ) := by norm_num
theorem n2 (r : ℚ) : r ^ 2 ≠ 2 := by exact_mod_cast not_sq (n := 2) (by exact_mod_cast i2) r
theorem n3 (r : ℚ) : r ^ 2 ≠ 3 := by exact_mod_cast not_sq (n := 3) (by exact_mod_cast i3) r
theorem n5 (r : ℚ) : r ^ 2 ≠ 5 := by exact_mod_cast not_sq (n := 5) (by exact_mod_cast i5) r
theorem n6 (r : ℚ) : r ^ 2 ≠ 6 := by exact_mod_cast not_sq (n := 6) (by exact_mod_cast i6) r

/-! ### The drills -/

/-- Multiplication by `α = 5 - 2√3` on `ℚ(√3)` over `ℚ` has the trace `10` and the determinant `13`.
There is a basis `1, √3`, the products are the ones of the explanation, and in this basis the matrix is
`(5, -6; -2, 5)`. -/
theorem norm_and_trace (s α : ℚ⟮√(3 : ℝ)⟯) (hs : s = gen ℚ √(3 : ℝ)) (hα : α = 5 - 2 * s) :
    LinearMap.trace ℚ _ (LinearMap.mulLeft ℚ α) = 10 ∧
    LinearMap.det (LinearMap.mulLeft ℚ α) = 13 ∧
    (s : ℝ) = √3 ∧ α * 1 = 5 - 2 * s ∧ α * s = -6 + 5 * s ∧
    (∃ b : Basis (Fin 2) ℚ ℚ⟮√(3 : ℝ)⟯, b 0 = 1 ∧ b 1 = s) ∧
    ∀ b : Basis (Fin 2) ℚ ℚ⟮√(3 : ℝ)⟯, b 0 = 1 → b 1 = s →
      LinearMap.toMatrix b b (LinearMap.mulLeft ℚ α) = !![5, -6; -2, 5] := by
  have h3 : √(3 : ℝ) ^ 2 = (3 : ℚ) := by exact_mod_cast s3
  have hq : s ^ 2 = (3 : ℚ) := hs ▸ gen_sq h3
  have e : α = ((5 : ℚ) : ℚ⟮√(3 : ℝ)⟯) + ((-2 : ℚ) : ℚ⟮√(3 : ℝ)⟯) * s := by
    rw [hα]; push_cast; ring
  have hn := quad_norm h3 n3 5 (-2)
  rw [← hs, ← e] at hn
  refine ⟨hn.2.trans (by norm_num), hn.1.trans (by norm_num), by rw [hs]; rfl, by rw [hα, mul_one],
    ?_, hs ▸ sqrt_basis h3 n3, fun b h0 h1 => ?_⟩
  · push_cast at hq
    rw [hα]; linear_combination -2 * hq
  · have := quad_mat b hq h0 h1 5 (-2)
    rw [← e, mat] at this
    rw [this]; norm_num

/-- `a + b√2` is reached if it is `(x + y√2)(3 + √2)` with integers `x`, `y`. -/
def Reached (a b : ℤ) : Prop := ∃ x y : ℤ, ((x : ℝ) + y * √2) * (3 + √2) = a + b * √2

/-- `a + b√2` with integers `a`, `b` is reached exactly if `7` divides `a - 3b`. So for each `b` the
right `a` are the members of one class modulo `7` (every seventh integer), and for no `b` are they one
class modulo `3`. Not all are reached, since `1` is not, and infinitely many are; all multiples of `7`
are reached, and the multiple `3` of `3` is not. The quotient is the one of the explanation, and the
multiplication by `3 + √2` on `ℚ(√2)` has the determinant `7`. -/
theorem how_many_reached :
    (∀ b : ℤ, {a : ℤ | Reached a b} = {a | a ≡ 3 * b [ZMOD 7]}) ∧
    (¬ ∀ a b, Reached a b) ∧
    (∀ b r : ℤ, {a : ℤ | Reached a b} ≠ {a | a ≡ r [ZMOD 3]}) ∧
    (¬ {t : ℤ × ℤ | Reached t.1 t.2}.Finite) ∧
    (∀ a b, Reached a b ↔ 7 ∣ a - 3 * b) ∧
    ¬ Reached 1 0 ∧ ¬ Reached 3 0 ∧ (∀ a b, Reached (7 * a) (7 * b)) ∧
    (∀ a b : ℤ, ((a : ℝ) + b * √2) / (3 + √2) = ((3 * a - 2 * b) + (3 * b - a) * √2) / 7) ∧
    LinearMap.det (LinearMap.mulLeft ℚ (3 + gen ℚ √(2 : ℝ))) = 7 := by
  have key (a b : ℤ) : Reached a b ↔ 7 ∣ a - 3 * b := by
    constructor
    · rintro ⟨x, y, h⟩
      have h' : ((3 * x + 2 * y - a : ℤ) : ℝ) + ((x + 3 * y - b : ℤ) : ℝ) * √2 = 0 := by
        push_cast; linear_combination h - y * s2
      have hb : x + 3 * y - b = 0 := by
        by_contra hne
        have hne' : ((x + 3 * y - b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hne
        refine i2 ⟨-(3 * x + 2 * y - a : ℤ) / (x + 3 * y - b : ℤ), ?_⟩
        rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hne']
        linarith
      have ha : 3 * x + 2 * y - a = 0 := by
        rw [hb] at h'
        exact_mod_cast (by simpa using h' : ((3 * x + 2 * y - a : ℤ) : ℝ) = 0)
      omega
    · rintro ⟨k, hk⟩
      have ha : (a : ℝ) = 3 * b + 7 * k := by exact_mod_cast (by linarith : a = 3 * b + 7 * k)
      refine ⟨b + 3 * k, -k, ?_⟩
      rw [ha]; push_cast; linear_combination -(k : ℝ) * s2
  have h7 (b : ℤ) : {a : ℤ | Reached a b} = {a | a ≡ 3 * b [ZMOD 7]} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, key, Int.modEq_comm, Int.modEq_iff_dvd]
  have h1 : ¬ Reached 1 0 := by rw [key]; decide
  have mul (a b : ℤ) : Reached (7 * a) (7 * b) := (key _ _).2 ⟨a - 3 * b, by ring⟩
  refine ⟨h7, fun h => h1 (h 1 0), fun b r h => ?_, fun h => ?_, key, h1, by rw [key]; decide, mul,
    fun a b => ?_, ?_⟩
  · have m1 : 3 * b ∈ {a : ℤ | Reached a b} := (key _ _).2 (by simp)
    have m2 : 3 * b + 7 ∈ {a : ℤ | Reached a b} := (key _ _).2 (by simp)
    rw [h, Set.mem_ofPred_eq, Int.ModEq] at m1 m2
    omega
  · refine Set.infinite_univ (α := ℤ) ((h.preimage (f := fun n : ℤ => (7 * n, 7 * 0)) ?_).subset
      fun n _ => mul n 0)
    intro m _ n _ hmn
    simpa using hmn
  · have : (3 : ℝ) + √2 ≠ 0 := by positivity
    rw [div_eq_div_iff this (by norm_num)]
    linear_combination -(3 * (b : ℝ) - a) * s2
  · have := (quad_norm (a := √(2 : ℝ)) (d := 2) (by exact_mod_cast s2) n2 3 1).1
    simp only [Rat.cast_ofNat, Rat.cast_one, one_mul] at this
    exact this.trans (by norm_num)

/-- The norm of a whole number is an integer. -/
theorem norm_int {K : Type*} [Field K] [NumberField K] {α : K} (h : IsIntegral ℤ α) :
    ∃ n : ℤ, Algebra.norm ℚ α = n := by
  classical
  have b := finBasis ℚ K
  rw [((norm_def (K := ℚ) α).2.2 b).1]
  exact Arche.Lessons.First.W8Whole.NormIntegral.norm_integer b α h

/-- A number of norm `1` is not `0`, and its inverse has the norm `1`. -/
theorem norm_inv_one {K : Type*} [Field K] [NumberField K] {α : K} (h : Algebra.norm ℚ α = 1) :
    α ≠ 0 ∧ Algebra.norm ℚ (1 / α) = 1 := by
  have h0 : α ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at h
    exact zero_ne_one h
  refine ⟨h0, ?_⟩
  have := map_mul (Algebra.norm ℚ) (1 / α) α
  rwa [one_div_mul_cancel h0, map_one, h, mul_one, eq_comm] at this

/-- A nonzero whole element of a number field has a whole inverse exactly if its norm is `1` or
`-1`. -/
theorem unit_iff {K : Type*} [Field K] [NumberField K] {α : K} (h0 : α ≠ 0)
    (h : IsIntegral ℤ α) :
    IsIntegral ℤ α⁻¹ ↔ Algebra.norm ℚ α = 1 ∨ Algebra.norm ℚ α = -1 := by
  classical
  have b := finBasis ℚ K
  rw [((norm_def (K := ℚ) α).2.2 b).1,
    ← (Arche.Lessons.First.W8Whole.NormIntegral.norm_integral b α).2.2 h]
  exact ⟨fun hi => ⟨_, hi, mul_inv_cancel₀ h0⟩,
    fun ⟨β, hβ, e⟩ => by rwa [← eq_inv_of_mul_eq_one_right e]⟩

/-- All five numbers are whole; the inverses of the first, the third and the fifth are whole, those of
the second and the fourth are not. The inverses are the ones of the explanation and the notes, and
the norms, each in the field of the square root that occurs, are `1`, `7`, `-1`, `-2` and `1`. In every
number field a nonzero whole number has a whole inverse exactly if its norm is `1` or `-1`. -/
theorem which_units (a b c d e : ℂ) (ha : a = 2 + (√3 : ℝ)) (hb : b = 3 + (√2 : ℝ))
    (hc : c = (1 + (√5 : ℝ)) / 2) (hd : d = 1 + (√3 : ℝ)) (he : e = 5 + 2 * (√6 : ℝ)) :
    (IsIntegral ℤ a⁻¹ ∧ ¬ IsIntegral ℤ b⁻¹ ∧ IsIntegral ℤ c⁻¹ ∧ ¬ IsIntegral ℤ d⁻¹ ∧
      IsIntegral ℤ e⁻¹) ∧
    (IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ IsIntegral ℤ c ∧ IsIntegral ℤ d ∧ IsIntegral ℤ e) ∧
    (a⁻¹ = 2 - (√3 : ℝ) ∧ b⁻¹ = (3 - (√2 : ℝ)) / 7 ∧ c⁻¹ = ((√5 : ℝ) - 1) / 2 ∧
      d⁻¹ = ((√3 : ℝ) - 1) / 2 ∧ e⁻¹ = 5 - 2 * (√6 : ℝ)) ∧
    d⁻¹ ^ 2 + d⁻¹ - 1 / 2 = 0 ∧
    (Algebra.norm ℚ (2 + gen ℚ √(3 : ℝ)) = 1 ∧ Algebra.norm ℚ (3 + gen ℚ √(2 : ℝ)) = 7 ∧
      Algebra.norm ℚ ((1 + gen ℚ √(5 : ℝ)) / 2) = -1 ∧ Algebra.norm ℚ (1 + gen ℚ √(3 : ℝ)) = -2 ∧
      Algebra.norm ℚ (5 + 2 * gen ℚ √(6 : ℝ)) = 1) ∧
    ∀ (K : Type*) [Field K] [NumberField K] (α : K), α ≠ 0 → IsIntegral ℤ α →
      (IsIntegral ℤ α⁻¹ ↔ Algebra.norm ℚ α = 1 ∨ Algebra.norm ℚ α = -1) := by
  have c2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by simpa using sq_root (d := 2) (by norm_num)
  have c3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by simpa using sq_root (d := 3) (by norm_num)
  have c5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by simpa using sq_root (d := 5) (by norm_num)
  have c6 : ((√6 : ℝ) : ℂ) ^ 2 = 6 := by simpa using sq_root (d := 6) (by norm_num)
  have ea : a⁻¹ = 2 - (√3 : ℝ) :=
    inv_eq_of_mul_eq_one_right (by rw [ha]; linear_combination -c3)
  have eb : b⁻¹ = (3 - (√2 : ℝ)) / 7 :=
    inv_eq_of_mul_eq_one_right (by rw [hb]; linear_combination -c2 / 7)
  have ec : c⁻¹ = ((√5 : ℝ) - 1) / 2 :=
    inv_eq_of_mul_eq_one_right (by rw [hc]; linear_combination c5 / 4)
  have ed : d⁻¹ = ((√3 : ℝ) - 1) / 2 :=
    inv_eq_of_mul_eq_one_right (by rw [hd]; linear_combination c3 / 2)
  have ee : e⁻¹ = 5 - 2 * (√6 : ℝ) :=
    inv_eq_of_mul_eq_one_right (by rw [he]; linear_combination -4 * c6)
  -- a root of `X² - pX + q` with integers `p`, `q` is whole
  have whole (z : ℂ) (p q : ℤ) (h : z ^ 2 - p * z + q = 0) : IsIntegral ℤ z :=
    ⟨X ^ 2 - C p * X + C q, by monicity!, by
      simpa only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C,
        algebraMap_int_eq, Int.coe_castRingHom] using h⟩
  have pd : d⁻¹ ^ 2 + d⁻¹ - 1 / 2 = 0 := by rw [ed]; linear_combination c3 / 4
  refine ⟨⟨whole _ 4 1 ?_, fun h => ?_, whole _ (-1) (-1) ?_, fun h => ?_, whole _ 10 1 ?_⟩,
    ⟨whole _ 4 1 ?_, whole _ 6 7 ?_, whole _ 1 (-1) ?_, whole _ 2 (-2) ?_, whole _ 10 1 ?_⟩,
    ⟨ea, eb, ec, ed, ee⟩, pd, ⟨?_, ?_, ?_, ?_, ?_⟩, fun K _ _ α h0 h => unit_iff h0 h⟩
  · rw [ea]; push_cast; linear_combination c3
  · have hr (r : ℚ) : (r : ℂ) ≠ b⁻¹ := by
      have := not_rat i2 (3 / 7) (b := -1 / 7) (by norm_num) r
      intro h
      apply this
      rw [h, eb]; push_cast; ring
    obtain ⟨⟨n, hn⟩, -⟩ := (quad_whole (p := 6 / 7) (q := 1 / 7)
      (by rw [eb]; push_cast; linear_combination c2 / 49) hr).1 h
    have : (6 : ℤ) = 7 * n := by exact_mod_cast (by linarith : (6 : ℚ) = 7 * n)
    omega
  · rw [ec]; push_cast; linear_combination c5 / 4
  · have hr (r : ℚ) : (r : ℂ) ≠ d⁻¹ := by
      have := not_rat i3 (-1 / 2) (b := 1 / 2) (by norm_num) r
      intro h
      apply this
      rw [h, ed]; push_cast; ring
    obtain ⟨-, n, hn⟩ := (quad_whole (p := -1) (q := -1 / 2)
      (by push_cast; linear_combination pd) hr).1 h
    have : (-1 : ℤ) = 2 * n := by exact_mod_cast (by linarith : (-1 : ℚ) = 2 * n)
    omega
  · rw [ee]; push_cast; linear_combination 4 * c6
  · rw [ha]; push_cast; linear_combination c3
  · rw [hb]; push_cast; linear_combination c2
  · rw [hc]; push_cast; linear_combination c5 / 4
  · rw [hd]; push_cast; linear_combination c3
  · rw [he]; push_cast; linear_combination 4 * c6
  · have := (quad_norm (a := √(3 : ℝ)) (d := 3) (by exact_mod_cast s3) n3 2 1).1
    simp only [Rat.cast_ofNat, Rat.cast_one, one_mul] at this
    exact this.trans (by norm_num)
  · have := (quad_norm (a := √(2 : ℝ)) (d := 2) (by exact_mod_cast s2) n2 3 1).1
    simp only [Rat.cast_ofNat, Rat.cast_one, one_mul] at this
    exact this.trans (by norm_num)
  · have := (quad_norm (a := √(5 : ℝ)) (d := 5) (by exact_mod_cast s5) n5 (1 / 2) (1 / 2)).1
    rw [show (1 + gen ℚ √(5 : ℝ)) / 2 = ((1 / 2 : ℚ) : ℚ⟮√(5 : ℝ)⟯) + (1 / 2 : ℚ) * gen ℚ √(5 : ℝ) by
      push_cast; ring]
    exact this.trans (by norm_num)
  · have := (quad_norm (a := √(3 : ℝ)) (d := 3) (by exact_mod_cast s3) n3 1 1).1
    simp only [Rat.cast_one, one_mul] at this
    exact this.trans (by norm_num)
  · have := (quad_norm (a := √(6 : ℝ)) (d := 6) (by exact_mod_cast s6) n6 5 2).1
    simp only [Rat.cast_ofNat] at this
    exact this.trans (by norm_num)

section Cubic
open Arche.Lessons.NumberFieldUnits.CubeRootTwo
open Arche.Lessons.First.W8Whole.NormExamples (trace_norm)

/-- Let `θ` be the real cube root of `2`. The complex number `7/(1 + θ)` is not whole. In `K = ℚ(θ)`,
where `t` is the number `θ`, the norm of `a + bθ + cθ²` is `a³ + 2b³ + 4c³ - 6abc`; so `1 + θ` has the
norm `3`, `7` has the norm `343` and the quotient has the norm `343/3`, which is not an integer, while
the norm of every whole number in a number field is an integer. -/
theorem does_it_divide (x : ℝ) (hx : x ^ 3 = 2) :
    ¬ IsIntegral ℤ (7 / (1 + (x : ℂ))) ∧
    x = θ ∧ (t : ℝ) = x ∧
    (∀ a b c : ℚ, Algebra.norm ℚ ((a : K) + b * t + c * t ^ 2) =
      a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c) ∧
    Algebra.norm ℚ (1 + t) = 3 ∧ Algebra.norm ℚ (7 : K) = 343 ∧
    Algebra.norm ℚ (7 / (1 + t)) = 343 / 3 ∧ (¬ ∃ n : ℤ, (343 / 3 : ℚ) = n) ∧
    ∀ (L : Type*) [Field L] [NumberField L] (α : L), IsIntegral ℤ α →
      ∃ n : ℤ, Algebra.norm ℚ α = n := by
  have hθ := θ_unique hx
  have formula (a b c : ℚ) : Algebra.norm ℚ ((a : K) + b * t + c * t ^ 2) =
      a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c :=
    ((norm_def (K := ℚ) _).2.2 B).1.trans (trace_norm a b c).2
  have h3 : Algebra.norm ℚ (1 + t) = 3 := by
    have := formula 1 1 0
    simp only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, add_zero] at this
    exact this.trans (by norm_num)
  have h7 : Algebra.norm ℚ (7 : K) = 343 := by
    have := formula 7 0 0
    simp only [Rat.cast_ofNat, Rat.cast_zero, zero_mul, add_zero] at this
    exact this.trans (by norm_num)
  have hq : Algebra.norm ℚ (7 / (1 + t)) = 343 / 3 := by
    have h0 : 1 + t ≠ 0 := by
      intro h
      rw [h, Algebra.norm_zero] at h3
      norm_num at h3
    have := map_mul (Algebra.norm ℚ) (7 / (1 + t)) (1 + t)
    rw [div_mul_cancel₀ _ h0, h7, h3] at this
    linarith
  have hn : ¬ ∃ n : ℤ, (343 / 3 : ℚ) = n := by
    rintro ⟨n, hn⟩
    have : (343 : ℤ) = 3 * n := by exact_mod_cast (by linarith : (343 : ℚ) = 3 * n)
    omega
  refine ⟨fun h => hn ?_, hθ, by rw [hθ]; rfl, formula, h3, h7, hq, hn,
    fun L _ _ α h => norm_int h⟩
  rw [← hq]
  let f : K →+* ℂ := Complex.ofRealHom.comp (algebraMap K ℝ)
  have hf : f (7 / (1 + t)) = 7 / (1 + (x : ℂ)) := by
    rw [map_div₀, map_add, map_one, map_ofNat, hθ]; rfl
  rw [← hf] at h
  exact norm_int ((isIntegral_algHom_iff f.toIntAlgHom f.injective).1 h)

end Cubic

/-- Let `θ` be the real cube root of `5`. There are exactly three complex numbers `r` with `r³ = 5`;
the sum of the three numbers `2 - r` is `6` and their product is `3`. The sum of the `r` is `0` and
`X³ - 5` is the product of the `X - r`. The homomorphisms of `ℚ(θ)` to `ℂ` send `θ` to these three
numbers, each by exactly one, so the images of `α = 2 - θ` are the `2 - r`; and `α` has the trace `6` and
the norm `3`. -/
theorem three_images (θ : ℝ) (hθ : θ ^ 3 = 5) :
    ∃ S : Finset ℂ, (∀ r, r ∈ S ↔ r ^ 3 = 5) ∧ S.card = 3 ∧ (S.image fun r => 2 - r).card = 3 ∧
      ∑ r ∈ S, (2 - r) = 6 ∧ ∏ r ∈ S, (2 - r) = 3 ∧
      ∑ r ∈ S, r = 0 ∧ (X ^ 3 - C 5 : ℂ[X]) = ∏ r ∈ S, (X - C r) ∧
      (∀ σ : ℚ⟮θ⟯ →+* ℂ, σ (gen ℚ θ) ∈ S ∧ σ (2 - gen ℚ θ) = 2 - σ (gen ℚ θ)) ∧
      (∀ r ∈ S, ∃! σ : ℚ⟮θ⟯ →+* ℂ, σ (gen ℚ θ) = r) ∧
      Algebra.trace ℚ ℚ⟮θ⟯ (2 - gen ℚ θ) = 6 ∧ Algebra.norm ℚ (2 - gen ℚ θ) = 3 := by
  classical
  have monic : (X ^ 3 - C 5 : ℂ[X]).Monic := monic_X_pow_sub_C 5 three_ne_zero
  have sep : (X ^ 3 - C 5 : ℂ[X]).Separable :=
    separable_X_pow_sub_C 5 (by norm_num) (by norm_num)
  have nodup := nodup_roots sep
  set S : Finset ℂ := (X ^ 3 - C 5 : ℂ[X]).roots.toFinset with hS
  have mem (r : ℂ) : r ∈ S ↔ r ^ 3 = 5 := by
    rw [hS, Multiset.mem_toFinset, mem_roots monic.ne_zero]
    simp [sub_eq_zero]
  have card : S.card = 3 := by
    rw [hS, Multiset.toFinset_card_of_nodup nodup, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_X_pow_sub_C]
  have prod : (X ^ 3 - C 5 : ℂ[X]) = ∏ r ∈ S, (X - C r) := by
    have := (IsAlgClosed.splits (X ^ 3 - C 5 : ℂ[X])).eq_prod_roots_of_monic monic
    conv_lhs => rw [this]
    rw [Finset.prod, hS, Multiset.toFinset_val, nodup.dedup]
  have sum0 : ∑ r ∈ S, r = 0 := by
    obtain ⟨x, y, z, hxy, hxz, hyz, e⟩ := Finset.card_eq_three.1 card
    rw [e, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
    rw [e, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz] at prod
    have e0 := congrArg (eval 0) prod
    have e1 := congrArg (eval 1) prod
    have e2 := congrArg (eval (-1)) prod
    simp at e0 e1 e2
    linear_combination e1 / 2 + e2 / 2 + e0
  have sum6 : ∑ r ∈ S, (2 - r) = 6 := by
    rw [Finset.sum_sub_distrib, sum0, Finset.sum_const, card]; norm_num
  have prod3 : ∏ r ∈ S, (2 - r) = 3 := by
    have := congrArg (eval 2) prod
    rw [eval_prod] at this
    simp at this
    rw [← this]; norm_num
  -- the minimal polynomial of `θ` is `X³ - 5`
  have irr : Irreducible (X ^ 3 - C 5 : ℚ[X]) :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_three fun q hq => by
      obtain ⟨n, rfl⟩ := WhichNumbersAreWhole.fraction_in_equation.2.2.2 (X ^ 3 - C 5) q
        (monic_X_pow_sub_C 5 three_ne_zero) (by simp [hq, map_ofNat])
      have hn : n ^ 3 = 5 := by exact_mod_cast hq
      have h1 : 1 < n := by by_contra! hc; nlinarith [sq_nonneg (n + 1), sq_nonneg n]
      nlinarith [sq_nonneg (n - 1), sq_nonneg n]
  have min : minpoly ℚ θ = X ^ 3 - C 5 :=
    (minpoly.eq_of_irreducible_of_monic irr (by simp [hθ])
      (monic_X_pow_sub_C 5 three_ne_zero)).symm
  have ia : IsIntegral ℚ θ := ⟨X ^ 3 - C 5, monic_X_pow_sub_C 5 three_ne_zero, by simp [hθ]⟩
  have : FiniteDimensional ℚ ℚ⟮θ⟯ := adjoin.finiteDimensional ia
  have gen3 : gen ℚ θ ^ 3 = 5 := Subtype.ext (by push_cast; exact hθ)
  have into (σ : ℚ⟮θ⟯ →+* ℂ) : σ (gen ℚ θ) ∈ S := by
    rw [mem, ← map_pow, gen3, map_ofNat]
  have ext (σ τ : ℚ⟮θ⟯ →ₐ[ℚ] ℂ) (h : σ (gen ℚ θ) = τ (gen ℚ θ)) : σ = τ :=
    (adjoin.powerBasis ia).algHom_ext (by simpa [adjoin.powerBasis_gen] using h)
  have onto (r : ℂ) (hr : r ∈ S) : ∃ σ : ℚ⟮θ⟯ →ₐ[ℚ] ℂ, σ (gen ℚ θ) = r := by
    have hr' : r ∈ (minpoly ℚ θ).aroots ℂ := by
      rw [mem_aroots, min]
      exact ⟨irr.ne_zero, by simp [(mem r).1 hr]⟩
    exact ⟨_, algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ia ⟨r, hr'⟩⟩
  refine ⟨S, mem, card, ?_, sum6, prod3, sum0, prod, fun σ => ⟨into σ, by rw [map_sub, map_ofNat]⟩, fun r hr => ?_,
    ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ sub_right_injective, card]
  · obtain ⟨σ, hσ⟩ := onto r hr
    refine ⟨σ.toRingHom, hσ, fun τ hτ => ?_⟩
    have := ext τ.toRatAlgHom σ (hτ.trans hσ.symm)
    rw [← this]; rfl
  · have h := trace_eq_sum_embeddings (K := ℚ) (L := ℚ⟮θ⟯) ℂ (x := 2 - gen ℚ θ)
    have e : ∑ σ : ℚ⟮θ⟯ →ₐ[ℚ] ℂ, σ (2 - gen ℚ θ) = ∑ r ∈ S, (2 - r) :=
      Finset.sum_nbij (fun σ => σ (gen ℚ θ)) (fun σ _ => into σ.toRingHom)
        (fun σ _ τ _ h => ext σ τ h) (fun r hr => by simpa using onto r hr) (fun σ _ => by rw [map_sub, map_ofNat])
    rw [e, sum6] at h
    exact_mod_cast (by simpa using h :
      ((Algebra.trace ℚ ℚ⟮θ⟯ (2 - gen ℚ θ) : ℚ) : ℂ) = 6)
  · have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (2 - gen ℚ θ)
    have e : ∏ σ : ℚ⟮θ⟯ →ₐ[ℚ] ℂ, σ (2 - gen ℚ θ) = ∏ r ∈ S, (2 - r) :=
      Finset.prod_nbij (fun σ => σ (gen ℚ θ)) (fun σ _ => into σ.toRingHom)
        (fun σ _ τ _ h => ext σ τ h) (fun r hr => by simpa using onto r hr) (fun σ _ => by rw [map_sub, map_ofNat])
    rw [e, prod3] at h
    exact_mod_cast (by simpa using h : ((Algebra.norm ℚ (2 - gen ℚ θ) : ℚ) : ℂ) = 3)

/-- The field `ℚ(√2, √3)` inside the real numbers. -/
noncomputable abbrev Q23 : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {√2, √3}

/-- `1, √3, √2, √6` are linearly independent over `ℚ`. -/
theorem independent (a b c d : ℚ) (h : (a : ℝ) + b * √3 + c * √2 + d * (√2 * √3) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  -- rational `x`, `y` with `x + y√3 = 0` are both `0`
  have ind {x y : ℚ} (h : (x : ℝ) + y * √3 = 0) : x = 0 ∧ y = 0 := by
    have hy : y = 0 := by
      by_contra hy
      have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
      refine i3 ⟨-x / y, ?_⟩
      push_cast
      rw [div_eq_iff hy']; linarith
    exact ⟨by rw [hy] at h; exact_mod_cast (by simpa using h : (x : ℝ) = 0), hy⟩
  -- `x² = n y²` with a rational number `n` that is not a square
  have sq {n x y : ℚ} (hn : ∀ r : ℚ, r ^ 2 ≠ n) (h : x ^ 2 = n * y ^ 2) : x = 0 ∧ y = 0 := by
    have hy : y = 0 := by
      by_contra hy
      exact hn (x / y) (by rw [div_pow, h]; field_simp)
    exact ⟨by rw [hy] at h; simpa using h, hy⟩
  have e : ((a ^ 2 + 3 * b ^ 2 - 2 * c ^ 2 - 6 * d ^ 2 : ℚ) : ℝ) +
      ((2 * a * b - 4 * c * d : ℚ) : ℝ) * √3 = 0 := by
    push_cast
    linear_combination (a + b * √3 - c * √2 - d * (√2 * √3)) * h - (b : ℝ) ^ 2 * s3 +
      (c + d * √3) ^ 2 * s2 + 2 * (d : ℝ) ^ 2 * s3
  obtain ⟨e1, e2⟩ := ind e
  have e3 : (a ^ 2 - 3 * b ^ 2 - 2 * (c ^ 2 - 3 * d ^ 2)) *
      (a ^ 2 - 3 * b ^ 2 + 2 * (c ^ 2 - 3 * d ^ 2)) = 0 := by
    linear_combination (a ^ 2 + 3 * b ^ 2 + 2 * c ^ 2 + 6 * d ^ 2) * e1 -
      3 * (2 * a * b + 4 * c * d) * e2
  rcases mul_eq_zero.1 e3 with h | h
  · obtain ⟨ha, hc⟩ := sq n2 (show a ^ 2 = 2 * c ^ 2 by linarith)
    obtain ⟨hb, hd⟩ := sq n2 (show b ^ 2 = 2 * d ^ 2 by linarith)
    exact ⟨ha, hb, hc, hd⟩
  · obtain ⟨ha, hd⟩ := sq n6 (show a ^ 2 = 6 * d ^ 2 by linarith)
    obtain ⟨hb, hc⟩ := sq n6 (show (3 * b) ^ 2 = 6 * c ^ 2 by linarith)
    exact ⟨ha, by linarith, hc, hd⟩

/-- `1, √3, √2, √6` is a basis of `ℚ(√2, √3)`, and the degree is `4`. -/
theorem basis23 (s u : Q23) (hs : (s : ℝ) = √3) (hu : (u : ℝ) = √2) :
    ∃ b : Basis (Fin 4) ℚ Q23, b 0 = 1 ∧ b 1 = s ∧ b 2 = u ∧ b 3 = u * s := by
  have h2 : √(2 : ℝ) ^ 2 = (2 : ℚ) := by exact_mod_cast s2
  have h3 : √(3 : ℝ) ^ 2 = (3 : ℚ) := by exact_mod_cast s3
  have f2 : FiniteDimensional ℚ ℚ⟮√(2 : ℝ)⟯ := adjoin.finiteDimensional (sqrt_integral h2)
  have f3 : FiniteDimensional ℚ ℚ⟮√(3 : ℝ)⟯ := adjoin.finiteDimensional (sqrt_integral h3)
  have d2 : finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 := by
    rw [adjoin.finrank (sqrt_integral h2), sqrt_minpoly h2 n2, natDegree_X_pow_sub_C]
  have d3 : finrank ℚ ℚ⟮√(3 : ℝ)⟯ = 2 := by
    rw [adjoin.finrank (sqrt_integral h3), sqrt_minpoly h3 n3, natDegree_X_pow_sub_C]
  have eq : Q23 = ℚ⟮√(2 : ℝ)⟯ ⊔ ℚ⟮√(3 : ℝ)⟯ := by
    rw [Q23, ← adjoin_union, Set.singleton_union]
  have fin : FiniteDimensional ℚ Q23 := by rw [eq]; infer_instance
  have le : finrank ℚ Q23 ≤ 4 := by
    rw [eq]
    exact (finrank_sup_le _ _).trans (by rw [d2, d3])
  have li : LinearIndependent ℚ ![(1 : Q23), s, u, u * s] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have := congrArg (Subtype.val : Q23 → ℝ) hg
    simp [Fin.sum_univ_four, hs, hu, Rat.smul_def] at this
    obtain ⟨h0, h1, h2, h3⟩ := independent (g 0) (g 1) (g 2) (g 3) (by linarith)
    intro i
    fin_cases i <;> assumption
  have card : Fintype.card (Fin 4) = finrank ℚ Q23 :=
    le_antisymm li.fintype_card_le_finrank (by simpa using le)
  exact ⟨basisOfLinearIndependentOfCardEqFinrank li card, by simp, by simp, by simp, by simp⟩

/-- In every field of degree `4` over `ℚ` a square root of `3` has the norm `9`. -/
theorem norm_four {K : Type*} [Field K] [NumberField K] (h4 : finrank ℚ K = 4) {s : K}
    (hs : s ^ 2 = 3) : Algebra.norm ℚ s = 9 := by
  have h3 : s ^ 2 = (3 : ℚ) := by exact_mod_cast hs
  have d3 : finrank ℚ ℚ⟮s⟯ = 2 := by
    rw [adjoin.finrank (sqrt_integral h3), sqrt_minpoly h3 n3, natDegree_X_pow_sub_C]
  have two : finrank ℚ⟮s⟯ K = 2 := by
    have := finrank_mul_finrank ℚ ℚ⟮s⟯ K
    rw [d3, h4] at this
    omega
  have := (quad_norm h3 n3 0 1).1
  simp only [Rat.cast_zero, Rat.cast_one, zero_add, one_mul] at this
  rw [Algebra.norm_eq_norm_adjoin, two, this]
  norm_num

/-- In `ℚ(√3)` the norm of `√3` is `-3`. The field `ℚ(√2, √3)` has the degree `4`, and there the norm
of `√3` is `9`, which is none of the other three options. A homomorphism to `ℂ` sends `√3` to one of
the two square roots of `3`, and to each of them by exactly two of the four. In a basis
`1, √3, √2, √6` (there is one) the matrix consists of two equal blocks with the determinant `-3`. The
norm is `9` in every field of degree `4` that contains a square root of `3`. -/
theorem field_matters (s u : Q23) (hs : (s : ℝ) = √3) (hu : (u : ℝ) = √2) :
    Algebra.norm ℚ (gen ℚ √(3 : ℝ)) = -3 ∧ finrank ℚ Q23 = 4 ∧
    (Algebra.norm ℚ s = 9 ∧ Algebra.norm ℚ s ≠ -3 ∧ Algebra.norm ℚ s ≠ -9 ∧ Algebra.norm ℚ s ≠ 3) ∧
    (Nat.card (Q23 →+* ℂ) = 4 ∧ (∀ σ : Q23 →+* ℂ, σ s = (√3 : ℝ) ∨ σ s = -(√3 : ℝ)) ∧
      Nat.card {σ : Q23 →+* ℂ // σ s = (√3 : ℝ)} = 2 ∧
      Nat.card {σ : Q23 →+* ℂ // σ s = -(√3 : ℝ)} = 2) ∧
    (u * s : ℝ) = √6 ∧
    (∃ b : Basis (Fin 4) ℚ Q23, b 0 = 1 ∧ b 1 = s ∧ b 2 = u ∧ b 3 = u * s) ∧
    (∀ b : Basis (Fin 4) ℚ Q23, b 0 = 1 → b 1 = s → b 2 = u → b 3 = u * s →
      LinearMap.toMatrix b b (LinearMap.mulLeft ℚ s) =
        !![0, 3, 0, 0; 1, 0, 0, 0; 0, 0, 0, 3; 0, 0, 1, 0]) ∧
    Matrix.det !![0, 3; 1, (0 : ℚ)] = -3 ∧
    ∀ (K : Type*) [Field K] [NumberField K] (x : K), finrank ℚ K = 4 → x ^ 2 = 3 →
      Algebra.norm ℚ x = 9 := by
  have h3 : √(3 : ℝ) ^ 2 = (3 : ℚ) := by exact_mod_cast s3
  have hsq : s ^ 2 = 3 := Subtype.ext (by push_cast; rw [hs]; exact s3)
  have hsq' : s ^ 2 = (3 : ℚ) := by exact_mod_cast hsq
  obtain ⟨b, hb⟩ := basis23 s u hs hu
  have h4 : finrank ℚ Q23 = 4 := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  have : NumberField Q23 := { to_finiteDimensional := b.finiteDimensional_of_finite }
  have h9 : Algebra.norm ℚ s = 9 := norm_four h4 hsq
  have c3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by simpa using sq_root (d := 3) (by norm_num)
  have count (r : ℂ) (hr : r ^ 2 = 3) : Nat.card {σ : Q23 →+* ℂ // σ s = r} = 2 := by
    have := (Arche.Lessons.First.W8Whole.Conjugates.conjugates b s).2.2.2.2.2 r
      (by rw [sqrt_minpoly hsq' n3]; simp [hr])
    rw [this, sqrt_minpoly hsq' n3, natDegree_X_pow_sub_C, h4]
  refine ⟨?_, h4, ⟨h9, by rw [h9]; norm_num, by rw [h9]; norm_num, by rw [h9]; norm_num⟩,
    ⟨?_, fun σ => ?_, count _ c3, count _ (by rw [neg_sq, c3])⟩, ?_, ⟨b, hb⟩, ?_, ?_,
    fun K _ _ x h hx => norm_four h hx⟩
  · have := (quad_norm h3 n3 0 1).1
    simp only [Rat.cast_zero, Rat.cast_one, zero_add, one_mul] at this
    exact this.trans (by norm_num)
  · rw [(Arche.Lessons.First.W8Whole.Embeddings.absolute Q23).2.1, h4]
  · have : (σ s) ^ 2 = ((√3 : ℝ) : ℂ) ^ 2 := by rw [← map_pow, hsq, c3, map_ofNat]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  · rw [hs, hu, ← Real.sqrt_mul (by norm_num)]; norm_num
  · intro b h0 h1 h2 h3
    have coord (x y z w : ℚ) (k : Fin 4) :
        b.repr ((x : Q23) + y * s + z * u + w * (u * s)) k = ![x, y, z, w] k := by
      have : (x : Q23) + y * s + z * u + w * (u * s) = ∑ k, ![x, y, z, w] k • b k := by
        simp [Fin.sum_univ_four, h0, h1, h2, h3, Rat.smul_def]
      rw [this, Basis.repr_sum_self]
    apply Matrix.ext
    intro k j
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
    fin_cases j
    · change b.repr (s * b 0) k = _
      rw [h0, show s * 1 = ((0 : ℚ) : Q23) + (1 : ℚ) * s + (0 : ℚ) * u + (0 : ℚ) * (u * s) by
        push_cast; ring, coord]
      fin_cases k <;> rfl
    · change b.repr (s * b 1) k = _
      rw [h1, show s * s = ((3 : ℚ) : Q23) + (0 : ℚ) * s + (0 : ℚ) * u + (0 : ℚ) * (u * s) by
        push_cast; linear_combination hsq, coord]
      fin_cases k <;> rfl
    · change b.repr (s * b 2) k = _
      rw [h2, show s * u = ((0 : ℚ) : Q23) + (0 : ℚ) * s + (0 : ℚ) * u + (1 : ℚ) * (u * s) by
        push_cast; ring, coord]
      fin_cases k <;> rfl
    · change b.repr (s * b 3) k = _
      rw [h3, show s * (u * s) = ((0 : ℚ) : Q23) + (0 : ℚ) * s + (3 : ℚ) * u + (0 : ℚ) * (u * s) by
        push_cast; linear_combination u * hsq, coord]
      fin_cases k <;> rfl
  · rw [Matrix.det_fin_two_of]; norm_num

/-- For an element `α` of a number field with the norm `1`: `1/α` has the norm `1`, and if `α` is whole
then so is `1/α`. The other two claims are false: `(3 + 4i)/5` in `ℚ(i)` has the norm `1`, and neither it
nor its inverse `(3 - 4i)/5` is whole. -/
theorem norm_one :
    (¬ ∀ (K : Type) [Field K] [NumberField K] (α : K), Algebra.norm ℚ α = 1 → IsIntegral ℤ α) ∧
    (∀ (K : Type*) [Field K] [NumberField K] (α : K), Algebra.norm ℚ α = 1 →
      Algebra.norm ℚ (1 / α) = 1) ∧
    (¬ ∀ (K : Type) [Field K] [NumberField K] (α : K), Algebra.norm ℚ α = 1 →
      IsIntegral ℤ (1 / α)) ∧
    (∀ (K : Type*) [Field K] [NumberField K] (α : K), Algebra.norm ℚ α = 1 → IsIntegral ℤ α →
      IsIntegral ℤ (1 / α)) ∧
    ∀ i : ℚ⟮Complex.I⟯, i = gen ℚ Complex.I →
      Algebra.norm ℚ ((3 + 4 * i) / 5) = 1 ∧ ¬ IsIntegral ℤ ((3 + 4 * i) / 5) ∧
      1 / ((3 + 4 * i) / 5) = (3 - 4 * i) / 5 ∧ ¬ IsIntegral ℤ ((3 - 4 * i) / 5) := by
  open Arche.Lessons.First.W8Whole.NormExamples in
  have wit : Algebra.norm ℚ ((3 + 4 * i) / 5) = 1 ∧ ¬ IsIntegral ℤ ((3 + 4 * i) / 5) ∧
      1 / ((3 + 4 * i) / 5) = (3 - 4 * i) / 5 ∧ ¬ IsIntegral ℤ ((3 - 4 * i) / 5) := by
    have h1 : Algebra.norm ℚ ((3 + 4 * i) / 5) = 1 :=
      ((norm_def (K := ℚ) _).2.2 E).1.trans gaussian.1
    have h2 := gaussian.2.2.1
    have e : 1 / ((3 + 4 * i) / 5) = (3 - 4 * i) / 5 := by
      rw [div_eq_iff (norm_inv_one h1).1]; linear_combination 16 / 25 * i_sq
    refine ⟨h1, h2, e, fun h => h2 ?_⟩
    have hn := (norm_inv_one h1).2
    rw [e] at hn
    have := (unit_iff (norm_inv_one hn).1 h).2 (Or.inl hn)
    rwa [← e, one_div, inv_inv] at this
  refine ⟨fun h => wit.2.1 (h _ _ wit.1), fun K _ _ α h => (norm_inv_one h).2,
    fun h => wit.2.2.2 (wit.2.2.1 ▸ h _ _ wit.1), fun K _ _ α h hw => ?_, ?_⟩
  · rw [one_div]
    exact (unit_iff (norm_inv_one h).1 hw).2 (Or.inl h)
  · rintro i rfl
    exact wit

/-- The complex number `α` has the degree `n` over `ℚ`, and in `ℚ(α)` it has the trace `T` and the
norm `N`. -/
def Data (n : ℕ) (T N : ℚ) (α : ℂ) : Prop :=
  finrank ℚ ℚ⟮α⟯ = n ∧ Algebra.trace ℚ ℚ⟮α⟯ (gen ℚ α) = T ∧ Algebra.norm ℚ (gen ℚ α) = N

/-- The polynomial `X³ - 2X² + cX - 5`. -/
noncomputable def cubic (c : ℚ) : ℚ[X] := X ^ 3 - 2 * X ^ 2 + C c * X - 5

theorem cubic_eq (c : ℚ) : cubic c = X ^ 3 - C 2 * X ^ 2 + C c * X - C 5 := rfl

theorem cubic_monic (c : ℚ) : (cubic c).Monic := by rw [cubic_eq]; monicity!

theorem cubic_natDegree (c : ℚ) : (cubic c).natDegree = 3 := by rw [cubic_eq]; compute_degree!

theorem cubic_coeff (c : ℚ) : (cubic c).coeff 0 = -5 ∧ (cubic c).coeff 1 = c ∧
    (cubic c).coeff 2 = -2 := by
  rw [cubic_eq]
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeff_X, coeff_C, coeff_X_pow]

/-- Degree, trace and norm of `α` in `ℚ(α)`, read from the minimal polynomial. -/
theorem data_iff {α : ℂ} (ia : IsIntegral ℚ α) :
    finrank ℚ ℚ⟮α⟯ = (minpoly ℚ α).natDegree ∧
    Algebra.trace ℚ ℚ⟮α⟯ (gen ℚ α) = -(minpoly ℚ α).coeff ((minpoly ℚ α).natDegree - 1) ∧
    Algebra.norm ℚ (gen ℚ α) = (-1) ^ (minpoly ℚ α).natDegree * (minpoly ℚ α).coeff 0 := by
  refine ⟨adjoin.finrank ia, ?_, ?_⟩
  · have := (adjoin.powerBasis ia).trace_gen_eq_nextCoeff_minpoly
    rw [adjoin.powerBasis_gen, minpoly_gen,
      nextCoeff_of_natDegree_pos (minpoly.natDegree_pos ia)] at this
    exact this
  · have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis ia)
    rw [adjoin.powerBasis_gen, minpoly_gen, adjoin.powerBasis_dim] at this
    exact this

/-- A number of positive degree is algebraic. -/
theorem data_integral {n : ℕ} {T N : ℚ} {α : ℂ} (hn : 0 < n) (h : Data n T N α) :
    IsIntegral ℚ α := by
  have : FiniteDimensional ℚ ℚ⟮α⟯ := FiniteDimensional.of_finrank_pos (h.1 ▸ hn)
  exact (IsIntegral.of_finite ℚ (gen ℚ α)).algebraMap (B := ℂ)

/-- A whole number has a minimal polynomial with integer coefficients. -/
theorem whole_coeff {α : ℂ} (h : IsIntegral ℤ α) (i : ℕ) :
    ∃ n : ℤ, (minpoly ℚ α).coeff i = n :=
  ⟨(minpoly ℤ α).coeff i, by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h, coeff_map]; rfl⟩

/-- A root of `X³ - 2X² + cX - 5` with an integer `c` is whole. -/
theorem cubic_whole {α : ℂ} (c : ℤ) (h : aeval α (cubic c) = 0) : IsIntegral ℤ α := by
  refine ⟨X ^ 3 - C 2 * X ^ 2 + C c * X - C 5, by monicity!, ?_⟩
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C, algebraMap_int_eq,
    Int.coe_castRingHom]
  simpa [cubic_eq, map_ofNat] using h

/-- `X³ - 2X² + cX - 5` is irreducible if it has no rational root. -/
theorem cubic_irreducible {c : ℚ} (h : ∀ x : ℚ, x ^ 3 - 2 * x ^ 2 + c * x - 5 ≠ 0) :
    Irreducible (cubic c) := by
  rw [(cubic_monic c).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [cubic_natDegree]; norm_num) (cubic_natDegree c).le]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => h x ?_
  simpa [cubic_eq] using (mem_roots'.1 hx).2

/-- A number of degree `3` whose trace is `2` and whose norm is `5` can be whole and can fail to be
whole. Its minimal polynomial is `X³ - 2X² + cX - 5` with a rational `c`, and it is whole exactly if
`c` is an integer. For `c = 0` and `c = 1/2` this polynomial has no rational root and is irreducible;
all its roots have the degree, the trace and the norm of the question; those for `c = 0` are whole and
those for `c = 1/2` are not. In degree `2` a number with this trace and norm is whole, and there is one. -/
theorem trace_and_norm :
    ((¬ ∀ α : ℂ, Data 3 2 5 α → IsIntegral ℤ α) ∧ (¬ ∀ α : ℂ, Data 3 2 5 α → ¬ IsIntegral ℤ α)) ∧
    (∀ α : ℂ, Data 3 2 5 α → ∃ c : ℚ, minpoly ℚ α = cubic c ∧
      (IsIntegral ℤ α ↔ ∃ n : ℤ, c = n)) ∧
    (∀ c : ℚ, c = 0 ∨ c = 1 / 2 → (∀ x : ℚ, x ^ 3 - 2 * x ^ 2 + c * x - 5 ≠ 0) ∧
      Irreducible (cubic c) ∧ ∀ α : ℂ, aeval α (cubic c) = 0 → Data 3 2 5 α) ∧
    (∀ α : ℂ, α ^ 3 - 2 * α ^ 2 - 5 = 0 → IsIntegral ℤ α) ∧
    (∀ α : ℂ, aeval α (cubic (1 / 2)) = 0 → ¬ IsIntegral ℤ α) ∧
    ((∀ α : ℂ, Data 2 2 5 α → IsIntegral ℤ α) ∧ ∃ α : ℂ, Data 2 2 5 α) := by
  have noroot (c : ℚ) (hc : c = 0 ∨ c = 1 / 2) (x : ℚ) : x ^ 3 - 2 * x ^ 2 + c * x - 5 ≠ 0 := by
    intro h
    -- `y = 2x` is an integer
    obtain ⟨n, hn⟩ : ∃ n : ℤ, c = n / 2 := by
      rcases hc with rfl | rfl
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
    have hn' : n = 0 ∨ n = 1 := by
      rcases hc with rfl | rfl
      · left; exact_mod_cast (by linarith : (n : ℚ) = 0)
      · right; exact_mod_cast (by linarith : (n : ℚ) = 1)
    have hy : (2 * x) ^ 3 - 4 * (2 * x) ^ 2 + 2 * n * (2 * x) - 40 = 0 := by
      rw [hn] at h; linear_combination 8 * h
    obtain ⟨y, e⟩ := WhichNumbersAreWhole.fraction_in_equation.2.2.2
      (X ^ 3 - C 4 * X ^ 2 + C (2 * n) * X - C 40) (2 * x) (by monicity!)
      (by simpa [map_ofNat] using hy)
    rw [e] at hy
    have hz : y ^ 3 - 4 * y ^ 2 + 2 * n * y - 40 = 0 := by exact_mod_cast hy
    have lo : 0 < y := by
      by_contra! hle
      rcases hn' with rfl | rfl <;> nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (neg_nonneg.2 hle)]
    have hi : y < 7 := by
      by_contra! hge
      rcases hn' with rfl | rfl <;> nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 hge)]
    rcases hn' with rfl | rfl <;> interval_cases y <;> omega
  have irr (c : ℚ) (hc : c = 0 ∨ c = 1 / 2) := cubic_irreducible (noroot c hc)
  have min (c : ℚ) (hc : c = 0 ∨ c = 1 / 2) (α : ℂ) (h : aeval α (cubic c) = 0) :
      minpoly ℚ α = cubic c :=
    (minpoly.eq_of_irreducible_of_monic (irr c hc) h (cubic_monic c)).symm
  have data (c : ℚ) (hc : c = 0 ∨ c = 1 / 2) (α : ℂ) (h : aeval α (cubic c) = 0) :
      Data 3 2 5 α := by
    obtain ⟨h1, h2, h3⟩ := data_iff (α := α) ⟨cubic c, cubic_monic c, h⟩
    rw [min c hc α h, cubic_natDegree] at h1 h2 h3
    refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
    · rw [(cubic_coeff c).2.2, neg_neg]
    · rw [(cubic_coeff c).1]; norm_num
  have ex (c : ℚ) : ∃ α : ℂ, aeval α (cubic c) = 0 :=
    IsAlgClosed.exists_aeval_eq_zero ℂ _ (by
      rw [degree_eq_natDegree (cubic_monic c).ne_zero, cubic_natDegree]; norm_num)
  have w0 (α : ℂ) (h : aeval α (cubic 0) = 0) : IsIntegral ℤ α := cubic_whole 0 (by simpa using h)
  have w1 (α : ℂ) (h : aeval α (cubic (1 / 2)) = 0) : ¬ IsIntegral ℤ α := by
    intro hw
    obtain ⟨n, hn⟩ := whole_coeff hw 1
    rw [min _ (Or.inr rfl) α h, (cubic_coeff _).2.1] at hn
    have : (1 : ℤ) = 2 * n := by exact_mod_cast (by linarith : (1 : ℚ) = 2 * n)
    omega
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun α h => ?_, fun c hc => ⟨noroot c hc, irr c hc, data c hc⟩,
    fun α h => w0 α (by simpa [cubic_eq, map_ofNat] using h), w1, fun α h => ?_, ?_⟩
  · obtain ⟨α, hα⟩ := ex (1 / 2)
    exact w1 α hα (h α (data _ (Or.inr rfl) α hα))
  · obtain ⟨α, hα⟩ := ex 0
    exact h α (data _ (Or.inl rfl) α hα) (w0 α hα)
  · have ia := data_integral (by norm_num) h
    obtain ⟨h1, h2, h3⟩ := data_iff ia
    have deg := h1.symm.trans h.1
    rw [h.2.1, deg] at h2
    rw [h.2.2, deg] at h3
    have e : minpoly ℚ α = cubic ((minpoly ℚ α).coeff 1) := by
      have lead := (minpoly.monic ia).coeff_natDegree
      rw [deg] at lead
      have l3 := (cubic_monic ((minpoly ℚ α).coeff 1)).coeff_natDegree
      rw [cubic_natDegree] at l3
      obtain ⟨c0, c1, c2⟩ := cubic_coeff ((minpoly ℚ α).coeff 1)
      ext i
      match i with
      | 0 => rw [c0]; linarith
      | 1 => rw [c1]
      | 2 => rw [c2]; norm_num at h2; linarith
      | 3 => rw [lead, l3]
      | i + 4 =>
        rw [coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by rw [cubic_natDegree]; omega)]
    refine ⟨_, e, fun hw => whole_coeff hw 1, fun ⟨n, hn⟩ => cubic_whole n ?_⟩
    rw [← hn, ← e, minpoly.aeval]
  · have ia := data_integral (by norm_num) h
    have : NumberField ℚ⟮α⟯ := { to_finiteDimensional := adjoin.finiteDimensional ia }
    have b := finBasis ℚ ℚ⟮α⟯
    have nd := (norm_def (K := ℚ) (gen ℚ α)).2.2 b
    have := Arche.Lessons.First.W8Whole.NormIntegral.quadratic b h.1 (gen ℚ α)
      ⟨5, by rw [← nd.1, h.2.2]; norm_num⟩ ⟨2, by rw [← nd.2, h.2.1]; norm_num⟩
    exact this.map (algebraMap ℚ⟮α⟯ ℂ).toIntAlgHom
  · -- `1 + 2i`
    have h0 : (1 + 2 * Complex.I) ^ 2 - (2 : ℚ) * (1 + 2 * Complex.I) + (5 : ℚ) = 0 := by
      push_cast; linear_combination 4 * Complex.I_sq
    have hr (r : ℚ) : (r : ℂ) ≠ 1 + 2 * Complex.I := by
      intro h
      have := congrArg Complex.im h
      norm_num at this
    have m := WhichNumbersAreWhole.quad_minpoly h0 hr
    have deg : (X ^ 2 - C 2 * X + C 5 : ℚ[X]).natDegree = 2 := by compute_degree!
    obtain ⟨h1, h2, h3⟩ := data_iff (α := 1 + 2 * Complex.I)
      ⟨X ^ 2 - C 2 * X + C 5, by monicity!, by simpa [map_ofNat] using h0⟩
    rw [m, deg] at h1 h2 h3
    exact ⟨_, h1, h2.trans (by simp [coeff_C]), h3.trans (by simp [coeff_X])⟩

end Arche.Drills.Items.WhatOrdinaryIntegersKnow

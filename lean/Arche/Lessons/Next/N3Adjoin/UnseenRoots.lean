import Arche.Lessons.Next.N3Adjoin.SumsOfRoots

/-!
# The sum of two roots that nobody has seen

Certifies `fld.adjoin.eg-unseen-roots`.
-/

namespace Arche.Lessons.Next.N3Adjoin.UnseenRoots

open Polynomial

/-! ### No real root -/

/-- The smallest value of `x⁴ + x + 1` is taken where `4x³ = -1`. There it is `¾x + 1`, and this is
positive because `x > -1`. -/
theorem smallest : ∃ a : ℝ, 4 * a ^ 3 = -1 ∧ (∀ x : ℝ, a ^ 4 + a + 1 ≤ x ^ 4 + x + 1) ∧
    a ^ 4 + a + 1 = 3 / 4 * a + 1 ∧ -1 < a ∧ 0 < a ^ 4 + a + 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, 4 * a ^ 3 = -1 := by
    have := intermediate_value_Icc (f := fun x : ℝ => 4 * x ^ 3) (a := -1) (b := 0) (by norm_num)
      (by fun_prop)
    obtain ⟨a, -, h⟩ := this (show (-1 : ℝ) ∈ Set.Icc _ _ by constructor <;> norm_num)
    exact ⟨a, h⟩
  have h1 : a ^ 4 + a + 1 = 3 / 4 * a + 1 := by linear_combination a / 4 * ha
  have h2 : -1 < a := by
    by_contra h
    nlinarith [sq_nonneg a, sq_nonneg (a - 1)]
  refine ⟨a, ha, fun x => ?_, h1, h2, by rw [h1]; linarith⟩
  -- the difference is `(x - a)² (x² + 2ax + 3a²)`
  have e : x ^ 4 + x + 1 - (a ^ 4 + a + 1) = (x - a) ^ 2 * ((x + a) ^ 2 + 2 * a ^ 2) := by
    linear_combination (x - a) * ha
  have : 0 ≤ (x - a) ^ 2 * ((x + a) ^ 2 + 2 * a ^ 2) := by positivity
  linarith

/-! ### Suppose there are roots -/

/-- Suppose that `X⁴ + X + 1` has four roots in some field, and let `y` be the sum of two of them,
`u` their product and `v` the product of the others. Then `y` satisfies `y⁶ - 4y² - 1 = 0`. -/
theorem suppose {F : Type*} [Field F] {a b c d : F}
    (h : (X ^ 4 + X + 1 : F[X]) = (X - C a) * (X - C b) * (X - C c) * (X - C d)) :
    a + b + c + d = 0 ∧
    (X ^ 4 + X + 1 : F[X]) = (X ^ 2 - C (a + b) * X + C (a * b)) *
      (X ^ 2 + C (a + b) * X + C (c * d)) ∧
    a * b + c * d = (a + b) ^ 2 ∧ (a + b) * (a * b - c * d) = 1 ∧ (a * b) * (c * d) = 1 ∧
    a + b ≠ 0 ∧ 4 = (a + b) ^ 4 - 1 / (a + b) ^ 2 ∧ (a + b) ^ 6 - 4 * (a + b) ^ 2 - 1 = 0 := by
  -- the coefficients of the product
  have e : (X ^ 4 + X + 1 : F[X]) = X ^ 4 + C (-(a + b + c + d)) * X ^ 3 +
      C (a * b + c * d + (a + b) * (c + d)) * X ^ 2 +
      C (-(a * b * (c + d) + c * d * (a + b))) * X + C (a * b * (c * d)) := by
    rw [h]; simp only [C_neg, C_add, C_mul]; ring
  have h3 := congrArg (fun p : F[X] => p.coeff 3) e
  have h2 := congrArg (fun p : F[X] => p.coeff 2) e
  have h1 := congrArg (fun p : F[X] => p.coeff 1) e
  have h0 := congrArg (fun p : F[X] => p.coeff 0) e
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one, coeff_C_mul, coeff_C] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have hs : a + b + c + d = 0 := by linear_combination h3
  have hcd : c + d = -(a + b) := by linear_combination hs
  have huv : a * b + c * d = (a + b) ^ 2 := by rw [hcd] at h2; linear_combination -h2
  have hy : (a + b) * (a * b - c * d) = 1 := by rw [hcd] at h1; linear_combination -h1
  have hp : a * b * (c * d) = 1 := h0.symm
  have hne : a + b ≠ 0 := fun h => by rw [h, zero_mul] at hy; exact zero_ne_one hy
  have h4 : 4 = (a + b) ^ 4 - 1 / (a + b) ^ 2 := by
    have : 1 / (a + b) ^ 2 = (a * b - c * d) ^ 2 := by
      rw [div_eq_iff (pow_ne_zero 2 hne), ← mul_pow, mul_comm (a * b - c * d), hy, one_pow]
    rw [this]
    linear_combination -4 * hp + (a * b + c * d + (a + b) ^ 2) * huv
  refine ⟨hs, ?_, huv, hy, hp, hne, h4, ?_⟩
  · rw [h, show (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      (X ^ 2 - C (a + b) * X + C (a * b)) * (X ^ 2 - C (c + d) * X + C (c * d)) by
        simp only [C_add, C_mul]; ring, hcd, C_neg]
    ring
  · field_simp at h4
    linear_combination -h4

/-! ### The equation for the sum has a real solution -/

/-- For `y = 0` the left side is `-1`, for `y = 2` it is `47`, so there is a solution between. -/
theorem between : (0 : ℝ) ^ 6 - 4 * 0 ^ 2 - 1 = -1 ∧ (2 : ℝ) ^ 6 - 4 * 2 ^ 2 - 1 = 47 ∧
    ∃ y : ℝ, 0 < y ∧ y < 2 ∧ y ^ 6 - 4 * y ^ 2 - 1 = 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have := intermediate_value_Ioo (f := fun y : ℝ => y ^ 6 - 4 * y ^ 2 - 1) (a := 0) (b := 2)
    (by norm_num) (by fun_prop)
  obtain ⟨y, hy, h⟩ := this (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
  exact ⟨y, hy.1, hy.2, h⟩

/-- The solution, to more places than the text gives. -/
theorem bounds {y : ℝ} (h0 : 0 < y) (h : y ^ 6 - 4 * y ^ 2 - 1 = 0) :
    1.45427 < y ∧ y < 1.454275 := by
  have hz : (y ^ 2) ^ 3 - 4 * y ^ 2 - 1 = 0 := by linear_combination h
  -- `z³ - 4z` grows for `z ≥ 2`
  have grow {z w : ℝ} (hz : 0 ≤ z) (hw : 2 ≤ w) (hzw : z ≤ w) : z ^ 3 - 4 * z ≤ w ^ 3 - 4 * w := by
    have : 0 ≤ (w - z) * (w ^ 2 + w * z + z ^ 2 - 4) :=
      mul_nonneg (by linarith) (by nlinarith [mul_nonneg (by linarith : 0 ≤ w) hz, sq_nonneg z])
    linarith
  constructor
  · by_contra! hy
    have h2 : y ^ 2 ≤ 1.45427 ^ 2 := pow_le_pow_left₀ h0.le hy 2
    have := grow (sq_nonneg y) (by norm_num) h2
    norm_num at this
    linarith
  · by_contra! hy
    have h2 : 1.454275 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
    have := grow (by norm_num) (le_trans (by norm_num) h2) h2
    norm_num at this
    linarith

/-! ### Two real factors -/

/-- With this `y` and `u = ½(y² + 1/y)`, `v = ½(y² - 1/y)` the three equations hold, and they give
the factorisation. -/
theorem factors {y : ℝ} (hy : y ≠ 0) (h : y ^ 6 - 4 * y ^ 2 - 1 = 0) :
    let u := 1 / 2 * (y ^ 2 + 1 / y)
    let v := 1 / 2 * (y ^ 2 - 1 / y)
    u + v = y ^ 2 ∧ y * (u - v) = 1 ∧ u * v = 1 ∧
    (X ^ 4 + X + 1 : ℝ[X]) = (X ^ 2 - C y * X + C u) * (X ^ 2 + C y * X + C v) := by
  intro u v
  have h1 : u + v = y ^ 2 := by ring
  have h2 : y * (u - v) = 1 := by simp only [u, v]; field_simp; ring
  have h3 : u * v = 1 := by
    simp only [u, v]; field_simp; linear_combination h
  refine ⟨h1, h2, h3, ?_⟩
  have e : (X ^ 2 - C y * X + C u) * (X ^ 2 + C y * X + C v) =
      X ^ 4 + C (u + v - y ^ 2) * X ^ 2 + C (y * (u - v)) * X + C (u * v) := by
    simp only [C_add, C_sub, C_mul, C_pow]; ring
  rw [e, h1, h2, h3, sub_self, C_0, C_1]
  ring

/-- A real polynomial `X² - sX + q` without real roots has two different roots in `ℂ`, found by a
square root. -/
theorem two_roots {s q : ℝ} (h : ∀ x : ℝ, x ^ 2 - s * x + q ≠ 0) :
    ∃ α β : ℂ, α ≠ β ∧ α + β = s ∧ α * β = q ∧
      (X ^ 2 - C s * X + C q : ℝ[X]).map (algebraMap ℝ ℂ) = (X - C α) * (X - C β) := by
  obtain ⟨α, β, hs, hq⟩ := SumsOfRoots.quadratic s q
  refine ⟨α, β, ?_, hs, hq, ?_⟩
  · rintro rfl
    apply h (s / 2)
    have : (s : ℂ) ^ 2 = 4 * q := by rw [← hs, ← hq]; ring
    have : s ^ 2 = 4 * q := by exact_mod_cast this
    linarith
  · simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, Complex.coe_algebraMap]
    rw [← hs, ← hq, C_add, C_mul]
    ring

/-- `fld.adjoin.eg-unseen-roots`. First `X⁴ + X + 1` has no real root. Then the equation for the sum
of two roots, if there are four in some field. Then its real solution `y ≈ 1.4543`, and the two real
factors, with `u ≈ 1.4013` and `v ≈ 0.7136`. Each has two roots in `ℂ`, and `y` is the sum of the
two roots of the first. -/
theorem unseen :
    ((∃ a : ℝ, 4 * a ^ 3 = -1 ∧ (∀ x : ℝ, a ^ 4 + a + 1 ≤ x ^ 4 + x + 1) ∧
        a ^ 4 + a + 1 = 3 / 4 * a + 1 ∧ -1 < a ∧ 0 < a ^ 4 + a + 1) ∧
      ∀ x : ℝ, (X ^ 4 + X + 1 : ℝ[X]).eval x ≠ 0) ∧
    (∀ (F : Type*) [Field F] (a b c d : F),
      (X ^ 4 + X + 1 : F[X]) = (X - C a) * (X - C b) * (X - C c) * (X - C d) →
      (X ^ 4 + X + 1 : F[X]) = (X ^ 2 - C (a + b) * X + C (a * b)) *
        (X ^ 2 + C (a + b) * X + C (c * d)) ∧
      a * b + c * d = (a + b) ^ 2 ∧ (a + b) * (a * b - c * d) = 1 ∧ (a * b) * (c * d) = 1 ∧
      4 = (a + b) ^ 4 - 1 / (a + b) ^ 2 ∧ (a + b) ^ 6 - 4 * (a + b) ^ 2 - 1 = 0) ∧
    ((0 : ℝ) ^ 6 - 4 * 0 ^ 2 - 1 = -1 ∧ (2 : ℝ) ^ 6 - 4 * 2 ^ 2 - 1 = 47) ∧
    ∃ y u v : ℝ, 0 < y ∧ y < 2 ∧ y ^ 6 - 4 * y ^ 2 - 1 = 0 ∧ |y - 1.4543| < 0.00005 ∧
      u = 1 / 2 * (y ^ 2 + 1 / y) ∧ v = 1 / 2 * (y ^ 2 - 1 / y) ∧
      |u - 1.4013| < 0.00005 ∧ |v - 0.7136| < 0.00005 ∧
      u + v = y ^ 2 ∧ y * (u - v) = 1 ∧ u * v = 1 ∧
      (X ^ 4 + X + 1 : ℝ[X]) = (X ^ 2 - C y * X + C u) * (X ^ 2 + C y * X + C v) ∧
      (∃ α β : ℂ, α ≠ β ∧ α + β = y ∧
        (X ^ 2 - C y * X + C u : ℝ[X]).map (algebraMap ℝ ℂ) = (X - C α) * (X - C β)) ∧
      ∃ γ δ : ℂ, γ ≠ δ ∧
        (X ^ 2 + C y * X + C v : ℝ[X]).map (algebraMap ℝ ℂ) = (X - C γ) * (X - C δ) := by
  have noroot (x : ℝ) : x ^ 4 + x + 1 ≠ 0 := by
    obtain ⟨a, -, h1, -, -, h2⟩ := smallest
    exact (h2.trans_le (h1 x)).ne'
  refine ⟨⟨smallest, fun x => by simpa using noroot x⟩, fun F _ a b c d h => ?_,
    ⟨between.1, between.2.1⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, h4, -, h5, h6⟩ := suppose h
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨y, h0, h2, h⟩ := between.2.2
    obtain ⟨lo, hi⟩ := bounds h0 h
    obtain ⟨e1, e2, e3, e4⟩ := factors h0.ne' h
    have sqlo : 1.45427 ^ 2 < y ^ 2 := pow_lt_pow_left₀ lo (by norm_num) two_ne_zero
    have sqhi : y ^ 2 < 1.454275 ^ 2 := pow_lt_pow_left₀ hi h0.le two_ne_zero
    have ilo : 1 / 1.454275 < 1 / y := one_div_lt_one_div_of_lt h0 hi
    have ihi : 1 / y < 1 / 1.45427 := one_div_lt_one_div_of_lt (by norm_num) lo
    norm_num at sqlo sqhi ilo ihi
    have ev (x : ℝ) := congrArg (eval x) e4
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one] at ev
    refine ⟨y, _, _, h0, h2, h, ?_, rfl, rfl, ?_, ?_, e1, e2, e3, e4, ?_, ?_⟩
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt, one_div y]; constructor <;> linarith
    · rw [abs_lt, one_div y]; constructor <;> linarith
    · obtain ⟨α, β, h1, h2, -, h3⟩ := two_roots (s := y) (q := 1 / 2 * (y ^ 2 + 1 / y))
        fun x hx => noroot x (by rw [ev x, hx, zero_mul])
      exact ⟨α, β, h1, h2, h3⟩
    · obtain ⟨α, β, h1, -, -, h3⟩ := two_roots (s := -y) (q := 1 / 2 * (y ^ 2 - 1 / y))
        fun x hx => noroot x (by
          rw [ev x, mul_eq_zero]; right; linear_combination hx)
      refine ⟨α, β, h1, ?_⟩
      rw [← h3, C_neg, neg_mul, sub_neg_eq_add]

end Arche.Lessons.Next.N3Adjoin.UnseenRoots

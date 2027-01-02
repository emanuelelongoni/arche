import Arche.Lessons.Next.N1Gaussian.Discs
import Arche.Lessons.Rings.FactorChains

/-!
# The equation `y² + 11 = x³`

The ring `ℤ[(1 + √-11)/2]` is `R 1 3`: pairs `p + qω` of integers with `ω² = ω - 3`. In it
`θ = √-11` is `2ω - 1`.
-/

namespace Arche.Lessons.Next.N5Equations.SquarePlusEleven

open QuadraticAlgebra Arche.Lessons.Next.N1Gaussian.Shared

/-- The ring `ℤ[(1 + √-11)/2]`. -/
abbrev S : Type := R 1 3

/-- `√-11 = 2ω - 1`. -/
def s : S := ⟨-1, 2⟩

theorem s_sq : s ^ 2 = -11 := by decide

/-- The elements of the ring are the numbers `(a + b√-11)/2` with integers `a ≡ b` modulo `2`, and
the norm of such a number is `(a² + 11b²)/4`. -/
theorem halves :
    (∀ z : S, ∃ a b : ℤ, a % 2 = b % 2 ∧ 2 * z = a + b * s ∧ 4 * norm z = a ^ 2 + 11 * b ^ 2) ∧
    ∀ a b : ℤ, a % 2 = b % 2 → ∃ z : S, 2 * z = a + b * s := by
  constructor
  · intro z
    refine ⟨2 * z.re + z.im, z.im, by omega, ?_, by rw [norm_eq]; ring⟩
    ext <;> simp [s]
    ring
  · intro a b h
    refine ⟨⟨(a - b) / 2, b⟩, ?_⟩
    ext <;> simp [s] <;> omega

/-! ## Step 1 -/

theorem odd {x y : ℤ} (h : y ^ 2 + 11 = x ^ 3) : ¬ 2 ∣ x := by
  rintro ⟨a, rfl⟩
  have e : (y ^ 2 + 11) % 8 = 0 := by rw [h, show (2 * a) ^ 3 = 8 * a ^ 3 by ring]; omega
  rcases Int.even_or_odd' y with ⟨k, rfl | rfl⟩
  · rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring] at e
    omega
  · -- the square of an odd number is `1` modulo `8`
    obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
    rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, hj] at e
    omega

theorem not_eleven {x y : ℤ} (h : y ^ 2 + 11 = x ^ 3) : ¬ 11 ∣ x := by
  rintro ⟨a, rfl⟩
  have dy : (11 : ℤ) ∣ y ^ 2 := ⟨121 * a ^ 3 - 1, by linear_combination h⟩
  obtain ⟨b, rfl⟩ := (show Prime (11 : ℤ) by norm_num).dvd_of_dvd_pow dy
  have : (11 : ℤ) = 121 * (11 * a ^ 3 - b ^ 2) := by linear_combination h
  omega

/-! ## Step 2 -/

theorem norm_factor (y : ℤ) : norm ((y : S) + s) = y ^ 2 + 11 := by
  rw [norm_eq]; simp [s]; ring

theorem factors {x y : ℤ} (h : y ^ 2 + 11 = x ^ 3) : ((y : S) + s) * (y - s) = (x : S) ^ 3 := by
  have t : (y : S) ^ 2 + 11 = (x : S) ^ 3 := by exact_mod_cast h
  linear_combination t - s_sq

theorem common {x y : ℤ} (h : y ^ 2 + 11 = x ^ 3) : IsRelPrime ((y : S) + s) (y - s) := by
  intro c h1 h2
  have d1 : c ∣ 2 * s := by
    have := dvd_sub h1 h2
    rwa [show (y : S) + s - (y - s) = 2 * s by ring] at this
  have n1 : norm c ∣ 44 := by
    have := map_dvd (norm : S →* ℤ) d1
    rwa [show norm (2 * s) = (44 : ℤ) by decide] at this
  have n2 : norm c ∣ x ^ 3 := by
    have := map_dvd (norm : S →* ℤ) h1
    rwa [norm_factor, h] at this
  have c2 : IsCoprime (2 : ℤ) x :=
    ((show Prime (2 : ℤ) by norm_num).coprime_iff_not_dvd).2 (odd h)
  have c11 : IsCoprime (11 : ℤ) x :=
    ((show Prime (11 : ℤ) by norm_num).coprime_iff_not_dvd).2 (not_eleven h)
  have cop : IsCoprime (44 : ℤ) (x ^ 3) := by
    have : IsCoprime (2 * 2 * 11 : ℤ) x := (c2.mul_left c2).mul_left c11
    exact (by simpa using this : IsCoprime (44 : ℤ) x).pow_right
  have u := cop.isUnit_of_dvd' n1 n2
  apply isUnit_of_norm
  rcases Int.isUnit_iff.1 u with e | e
  · exact e
  · have := norm_nonneg (by norm_num : (1 : ℤ) ^ 2 < 4 * 3) c
    omega

/-! ## Step 3 -/

theorem domain : IsDomain S := isDomain (by norm_num)

/-- The ring has division with remainder, so its ideals are principal. -/
theorem principal : IsPrincipalIdealRing S := by
  have := domain
  have pair := (Arche.Lessons.Next.N1Gaussian.Discs.discs (m := 11) (by norm_num)).2.2.2.mpr
    (by norm_num)
  have div : Arche.Lessons.Rings.Euclid.HasDivision
    (Arche.Lessons.Next.N1Gaussian.Discs.size 1 3) := pair.2
  refine ⟨fun I => ?_⟩
  have parts := Arche.Lessons.Rings.Euclid.generator_of_division div I
  by_cases h : I = ⊥
  · exact ⟨0, (parts.2 h).2.1⟩
  · obtain ⟨⟨a, ha⟩, H⟩ := parts.1 h
    exact ⟨a.1, (H a ha).2⟩

theorem units {z : S} (hz : IsUnit z) : z = 1 ∨ z = -1 := by
  have n := (isUnit_iff (by norm_num)).1 hz
  obtain ⟨a, b, -, e, N⟩ := halves.1 z
  rw [n] at N
  have hb : b = 0 := by
    by_contra v
    have := sq_pos_of_ne_zero v
    nlinarith [sq_nonneg a]
  subst hb
  have ha : (a - 2) * (a + 2) = 0 := by linear_combination -N
  have two : (2 : S) ≠ 0 := by decide
  have := domain
  rcases mul_eq_zero.1 ha with k | k
  · left
    obtain rfl : a = 2 := by omega
    exact mul_left_cancel₀ two (by simpa using e)
  · right
    obtain rfl : a = -2 := by omega
    exact mul_left_cancel₀ two (by simpa using e)

theorem cube {x y : ℤ} (h : y ^ 2 + 11 = x ^ 3) : ∃ z : S, (y : S) + s = z ^ 3 := by
  classical
  have := domain
  have := principal
  have : UniqueFactorizationMonoid S := Arche.FactorChains.pid S
  let := UniqueFactorizationMonoid.toGCDMonoid S
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.2 (common h)) (factors h)
  rcases units u.isUnit with v | v <;> rw [v] at hu
  · exact ⟨z, by linear_combination -hu⟩
  · exact ⟨-z, by linear_combination -hu⟩

/-! ## Step 4 -/

/-- The two equations of coefficients, and what they leave. -/
theorem coefficients {a b y : ℤ} (h1 : 8 * y = a * (a ^ 2 - 33 * b ^ 2))
    (h2 : 8 = b * (3 * a ^ 2 - 11 * b ^ 2)) :
    (b = -1 ∧ (a = 1 ∧ y = -4 ∨ a = -1 ∧ y = 4)) ∨
      (b = 2 ∧ (a = 4 ∧ y = -58 ∨ a = -4 ∧ y = 58)) := by
  have hb : b ∣ 8 := ⟨_, h2⟩
  have le := Int.le_of_dvd (by norm_num) hb
  have ge : -8 ≤ b := by
    have := Int.le_of_dvd (by norm_num) ((neg_dvd).2 hb)
    omega
  -- every divisor of `8` gives a value for `3a²`
  have cases : (b = -1 ∧ 3 * a ^ 2 = 3) ∨ (b = 2 ∧ 3 * a ^ 2 = 48) ∨ a ^ 2 = 58 ∨ a ^ 2 = 235 := by
    generalize a ^ 2 = t at h2 ⊢
    interval_cases b <;> omega
  have bound (n : ℤ) (hn : 0 ≤ n) (h : a ^ 2 < (n + 1) ^ 2) : -n ≤ a ∧ a ≤ n := by
    have := abs_lt_of_sq_lt_sq h (by omega)
    rw [abs_lt] at this
    omega
  rcases cases with ⟨rfl, e⟩ | ⟨rfl, e⟩ | e | e
  · left
    have : (a - 1) * (a + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with k | k
    · obtain rfl : a = 1 := by omega
      exact ⟨rfl, .inl ⟨rfl, by omega⟩⟩
    · obtain rfl : a = -1 := by omega
      exact ⟨rfl, .inr ⟨rfl, by omega⟩⟩
  · right
    have : (a - 4) * (a + 4) = 0 := by linarith
    rcases mul_eq_zero.1 this with k | k
    · obtain rfl : a = 4 := by omega
      exact ⟨rfl, .inl ⟨rfl, by omega⟩⟩
    · obtain rfl : a = -4 := by omega
      exact ⟨rfl, .inr ⟨rfl, by omega⟩⟩
  · obtain ⟨l, r⟩ := bound 7 (by norm_num) (by rw [e]; norm_num)
    interval_cases a <;> norm_num at e
  · obtain ⟨l, r⟩ := bound 15 (by norm_num) (by rw [e]; norm_num)
    interval_cases a <;> norm_num at e

/-- The coefficients of `1` and `√-11` in the ring are determined. -/
theorem compareS {a b c d : ℤ} (h : (a : S) + b * s = c + d * s) : a = c ∧ b = d := by
  have r := congrArg re h
  have i := congrArg im h
  simp [s] at r i
  omega

/-- Exactly the four solutions. -/
theorem solutions (x y : ℤ) : y ^ 2 + 11 = x ^ 3 ↔
    (x = 3 ∧ (y = 4 ∨ y = -4)) ∨ (x = 15 ∧ (y = 58 ∨ y = -58)) := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := cube h
    obtain ⟨a, b, -, e, N⟩ := halves.1 z
    have E : 8 * ((y : S) + s) =
        ((a * (a ^ 2 - 33 * b ^ 2) : ℤ) : S) + ((b * (3 * a ^ 2 - 11 * b ^ 2) : ℤ) : S) * s := by
      push_cast
      rw [hz, show 8 * z ^ 3 = (2 * z) ^ 3 by ring, e]
      linear_combination (3 * (a : S) * b ^ 2 + b ^ 3 * s) * s_sq
    obtain ⟨h1, h2⟩ := compareS (a := 8 * y) (b := 8)
      (c := a * (a ^ 2 - 33 * b ^ 2)) (d := b * (3 * a ^ 2 - 11 * b ^ 2)) (by push_cast at E ⊢; linear_combination E)
    -- `x` is the norm of `z`
    have hx : x = norm z := by
      have : x ^ 3 = norm z ^ 3 := by rw [← map_pow, ← hz, norm_factor, h]
      exact (Odd.strictMono_pow (by decide : Odd 3)).injective this
    rcases coefficients h1 h2 with ⟨rfl, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩ | ⟨rfl, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩ <;> omega
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;> norm_num

/-! ## Step 5 and part (b), in the complex numbers -/

/-- `√-11` in `ℂ`. -/
noncomputable def θ : ℂ := √(11 : ℝ) * Complex.I

theorem θ_sq : θ ^ 2 = -11 := by
  have e : ((√(11 : ℝ) : ℝ) : ℂ) ^ 2 = 11 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  rw [θ, mul_pow, e, Complex.I_sq]; ring

/-- The coefficients of `1` and `√-11` are determined. -/
theorem compare {a b c d : ℤ} (h : (a : ℂ) + b * θ = c + d * θ) : a = c ∧ b = d := by
  have p : √(11 : ℝ) ≠ 0 := by positivity
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp [θ, p] at r i
  exact ⟨r, i⟩

theorem not_cube (a b : ℤ) : 4 + θ ≠ (a + b * θ) ^ 3 := by
  intro h
  have E : ((4 : ℤ) : ℂ) + (1 : ℤ) * θ =
      ((a ^ 3 - 33 * a * b ^ 2 : ℤ) : ℂ) + ((3 * a ^ 2 * b - 11 * b ^ 3 : ℤ) : ℂ) * θ := by
    push_cast
    linear_combination h + (3 * (a : ℂ) * b ^ 2 + b ^ 3 * θ) * θ_sq
  obtain ⟨h1, h2⟩ := compare E
  -- step 4 with the even numbers `2a`, `2b`
  rcases coefficients (a := 2 * a) (b := 2 * b) (y := 4) (by linear_combination 8 * h1)
    (by linear_combination 8 * h2) with ⟨k, -⟩ | ⟨-, ⟨-, k⟩ | ⟨-, k⟩⟩ <;> omega

/-- nt.equations.square-plus-eleven.proof. (a) The four solutions of `y² + 11 = x³`. (b) The two
cubes in the complex numbers, with `θ = i√11`, and `4 + √-11` is not a cube in `ℤ[√-11]`. -/
theorem squarePlusEleven :
    (∀ x y : ℤ, y ^ 2 + 11 = x ^ 3 ↔
      (x = 3 ∧ (y = 4 ∨ y = -4)) ∨ (x = 15 ∧ (y = 58 ∨ y = -58))) ∧
    (58 + √(11 : ℝ) * Complex.I = (-2 + √(11 : ℝ) * Complex.I) ^ 3 ∧
      4 + √(11 : ℝ) * Complex.I = ((-1 - √(11 : ℝ) * Complex.I) / 2) ^ 3 ∧
      ∀ a b : ℤ, 4 + √(11 : ℝ) * Complex.I ≠ (a + b * (√(11 : ℝ) * Complex.I)) ^ 3) := by
  refine ⟨solutions, ?_, ?_, not_cube⟩
  · change 58 + θ = (-2 + θ) ^ 3
    linear_combination (6 - θ) * θ_sq
  · change 4 + θ = ((-1 - θ) / 2) ^ 3
    linear_combination ((3 + θ) / 8) * θ_sq

end Arche.Lessons.Next.N5Equations.SquarePlusEleven

import Arche.Lessons.First.W8Whole.GaussianExamples

/-! Certificates for the fixed drills of `dev.nt.whole.gaussian-table.when-i-is-admitted`.

`G` is the ring of the Gaussian integers `a + bi` with integers `a`, `b`, `i` is its number with
`i² = -1`, `N` is the norm `a² + b²`, and `star` is the reflection `a + bi ↦ a - bi`. Where a drill
divides or measures distances, the numbers are complex numbers. -/

set_option autoImplicit false

namespace Arche.Drills.Items.WhenIIsAdmitted

open Arche.Gauss Zsqrtd Arche.Lessons.First.W8Whole.GaussianTable
open Arche.Lessons.First.W8Whole.GaussianExamples

/-- The four numbers `1, -1, i, -i`. -/
def four : Finset G := {1, -1, i, -i}

/-- `w` is `z` times one of `1, -1, i, -i`. -/
def Times (z w : G) : Prop := ∃ u ∈ four, w = u * z

instance (z w : G) : Decidable (Times z w) := by unfold Times; infer_instance

/-- The four numbers are the units of the Gaussian integers. -/
theorem mem_four (z : G) : z ∈ four ↔ IsUnit z := by
  rw [← associated_one_iff_isUnit, Associated.comm, associated_iff]
  simp [four]

/-- `when-i-is-admitted/associated`. Of the four options `-2 - 3i` and `3 - 2i` are `2 + 3i` times
one of `1, -1, i, -i`, and the other two are not. -/
theorem associated :
    Times (2 + 3 * i) (-2 - 3 * i) ∧ ¬ Times (2 + 3 * i) (3 + 2 * i) ∧
    Times (2 + 3 * i) (3 - 2 * i) ∧ ¬ Times (2 + 3 * i) (2 - 3 * i) ∧
    -- the notes and the explanation: the products, the reflections and the norms
    (3 + 2 * i : G) = i * (2 - 3 * i) ∧ (2 - 3 * i : G) = star (2 + 3 * i) ∧
    (3 + 2 * i : G) = star (3 - 2 * i) ∧
    (-(2 + 3 * i) : G) = -2 - 3 * i ∧ (i * (2 + 3 * i) : G) = -3 + 2 * i ∧
    (-i * (2 + 3 * i) : G) = 3 - 2 * i ∧
    N (2 + 3 * i) = 13 ∧ N (3 + 2 * i) = 13 ∧ N (2 - 3 * i) = 13 := by decide

/-- `when-i-is-admitted/two-ways`. The products are `8 + 9i` and `12 + i`, and the only integers
`0 < x < y` with `x² + y² = 145` are `1, 12` and `8, 9`. So the two values of `x` are `1` and `8`. -/
theorem two_ways :
    {q : ℤ × ℤ | 0 < q.1 ∧ q.1 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = 145} = {(1, 12), (8, 9)} ∧
    ((2 + i) * (5 + 2 * i) : G) = 8 + 9 * i ∧ ((2 + i) * (5 - 2 * i) : G) = 12 + i ∧
    N (8 + 9 * i) = 145 ∧ N (12 + i) = 145 ∧
    (145 : ℕ) = 5 * 29 ∧ 5 = 2 ^ 2 + 1 ^ 2 ∧ 29 = 5 ^ 2 + 2 ^ 2 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h0, h1, h⟩
    have hx : x ≤ 8 := by nlinarith
    have hy : y ≤ 12 := by nlinarith
    have hy0 : 0 < y := by omega
    interval_cases x <;> interval_cases y <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- The square of the distance between two points, in coordinates. -/
theorem dist_sq (z w : ℂ) : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

/-- `when-i-is-admitted/round-off`. The point `2 + 3i` is the only Gaussian integer nearest to the
quotient of `7 + 5i` and `2 - i`, and the remainder has the norm `1`. -/
theorem round_off :
    (∀ x y : ℤ, (∀ u v : ℤ, ‖(7 + 5 * Complex.I) / (2 - Complex.I) - (x + y * Complex.I)‖ ≤
        ‖(7 + 5 * Complex.I) / (2 - Complex.I) - (u + v * Complex.I)‖) ↔ x = 2 ∧ y = 3) ∧
    ‖(7 + 5 * Complex.I) - (2 + 3 * Complex.I) * (2 - Complex.I)‖ ^ 2 = 1 ∧
    -- the explanation
    (7 + 5 * Complex.I) / (2 - Complex.I) = (7 + 5 * Complex.I) * (2 + Complex.I) / 5 ∧
    (7 + 5 * Complex.I) * (2 + Complex.I) / 5 = (9 + 17 * Complex.I) / 5 ∧
    (9 + 17 * Complex.I) / 5 = 1.8 + 3.4 * Complex.I ∧
    (2 + 3 * Complex.I) * (2 - Complex.I) = 7 + 4 * Complex.I ∧
    (7 + 5 * Complex.I) - (2 + 3 * Complex.I) * (2 - Complex.I) = Complex.I ∧
    N (2 - i) = 5 := by
  have I2 := Complex.I_sq
  have c : (2 - Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have q1 : (7 + 5 * Complex.I) / (2 - Complex.I) = (7 + 5 * Complex.I) * (2 + Complex.I) / 5 := by
    rw [div_eq_div_iff c (by norm_num)]; linear_combination (7 + 5 * Complex.I) * I2
  have q2 : (7 + 5 * Complex.I) * (2 + Complex.I) / 5 = (9 + 17 * Complex.I) / 5 := by
    linear_combination I2
  have q3 : (9 + 17 * Complex.I) / 5 = 1.8 + 3.4 * Complex.I := by ring
  have r : (7 + 5 * Complex.I) - (2 + 3 * Complex.I) * (2 - Complex.I) = Complex.I := by
    linear_combination 3 * I2
  refine ⟨fun x y => ?_, by rw [r]; simp, q1, q2, q3, by linear_combination -3 * I2, r, by decide⟩
  -- the square of the distance to a Gaussian integer
  have d (u v : ℤ) : ‖(7 + 5 * Complex.I) / (2 - Complex.I) - (u + v * Complex.I)‖ ^ 2 =
      ((9 - 5 * u : ℤ) ^ 2 + (17 - 5 * v : ℤ) ^ 2 : ℝ) / 25 := by
    rw [q1, q2, show (9 + 17 * Complex.I) / 5 = ((9 / 5 : ℝ) : ℂ) + (17 / 5 : ℝ) * Complex.I by
      push_cast; ring, dist_sq]
    simp
    ring
  have key (u v : ℤ) : ‖(7 + 5 * Complex.I) / (2 - Complex.I) - (x + y * Complex.I)‖ ≤
      ‖(7 + 5 * Complex.I) / (2 - Complex.I) - (u + v * Complex.I)‖ ↔
      (9 - 5 * x) ^ 2 + (17 - 5 * y) ^ 2 ≤ (9 - 5 * u) ^ 2 + (17 - 5 * v) ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), d, d, div_le_div_iff_of_pos_right (by norm_num)]
    exact_mod_cast Iff.rfl
  simp only [key]
  constructor
  · intro h
    have h := h 2 3
    have h1 := abs_lt.mp (abs_lt_of_sq_lt_sq
      (by nlinarith [sq_nonneg (17 - 5 * y)] : (9 - 5 * x) ^ 2 < 3 ^ 2) (by norm_num))
    have h2 := abs_lt.mp (abs_lt_of_sq_lt_sq
      (by nlinarith [sq_nonneg (9 - 5 * x)] : (17 - 5 * y) ^ 2 < 3 ^ 2) (by norm_num))
    omega
  · rintro ⟨rfl, rfl⟩ u v
    have a : 1 ≤ |9 - 5 * u| := by rw [le_abs]; omega
    have b : 2 ≤ |17 - 5 * v| := by rw [le_abs]; omega
    have a := pow_le_pow_left₀ (by norm_num) a 2
    have b := pow_le_pow_left₀ (by norm_num) b 2
    rw [sq_abs] at a b
    linarith

/-- The point `a + b√(-d)` of the plane. -/
noncomputable def point (d : ℕ) (a b : ℤ) : ℂ := a + b * (√d * Complex.I)

/-- Every complex number has a point `a + b√(-d)` at a distance less than `1`. -/
def Covers (d : ℕ) : Prop := ∀ z : ℂ, ∃ a b : ℤ, ‖z - point d a b‖ < 1

/-- The middle of the rectangle with the corners `0`, `1`, `√(-d)` and `1 + √(-d)`. -/
noncomputable def middle (d : ℕ) : ℂ := (1 + √d * Complex.I) / 2

/-- `√(-d)` is a square root of `-d`. -/
theorem root (d : ℕ) : (√d * Complex.I) ^ 2 = -(d : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  simp

theorem point_sq (d : ℕ) (z : ℂ) (a b : ℤ) :
    ‖z - point d a b‖ ^ 2 = (z.re - a) ^ 2 + (z.im - b * √d) ^ 2 := by
  rw [dist_sq]; simp [point]

/-- No point of the plane is farther from the grid than the middle of a rectangle. -/
theorem near {d : ℕ} (hd : 0 < d) (z : ℂ) : ∃ a b : ℤ, ‖z - point d a b‖ ≤ √(1 + d) / 2 := by
  have s0 : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have ss : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have tt : √(1 + d : ℝ) ^ 2 = 1 + d := Real.sq_sqrt (by positivity)
  refine ⟨round z.re, round (z.im / √d), ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), point_sq, div_pow, tt]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round z.re) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round (z.im / √d)) 2
  rw [sq_abs] at h1 h2
  have e : z.im - round (z.im / √d) * √d = (z.im / √d - round (z.im / √d)) * √d := by
    field_simp
  rw [e, mul_pow, ss]
  nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) d)]

theorem middle_sq (d : ℕ) (a b : ℤ) :
    ‖middle d - point d a b‖ ^ 2 = ((1 - 2 * a) ^ 2 + (1 - 2 * b) ^ 2 * d) / 4 := by
  have ss : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have re : (middle d).re = 1 / 2 := by simp [middle]
  have im : (middle d).im = √d / 2 := by simp [middle]
  rw [point_sq, re, im]
  linear_combination ((1 - 2 * b) ^ 2 / 4 : ℝ) * ss

/-- Every point of the grid has at least the distance `√(1 + d) / 2` from the middle. -/
theorem middle_far (d : ℕ) (a b : ℤ) : √(1 + d) / 2 ≤ ‖middle d - point d a b‖ := by
  have tt : √(1 + d : ℝ) ^ 2 = 1 + d := Real.sq_sqrt (by positivity)
  have odd (n : ℤ) : (1 : ℝ) ≤ (1 - 2 * n) ^ 2 := by
    have h : 1 ≤ |1 - 2 * n| := by rw [le_abs]; omega
    have h := pow_le_pow_left₀ (by norm_num) h 2
    rw [sq_abs] at h
    exact_mod_cast h
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), middle_sq, div_pow, tt]
  nlinarith [odd a, mul_le_mul_of_nonneg_right (odd b) (Nat.cast_nonneg (α := ℝ) d)]

/-- The four corners have exactly this distance. -/
theorem corners (d : ℕ) (a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ‖middle d - point d a b‖ = √(1 + d) / 2 := by
  have tt : √(1 + d : ℝ) ^ 2 = 1 + d := Real.sq_sqrt (by positivity)
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), middle_sq, div_pow, tt]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem less_iff (d : ℕ) : √(1 + d) / 2 < 1 ↔ d < 3 := by
  rw [div_lt_one two_pos, Real.sqrt_lt' two_pos]
  constructor
  · intro h
    have : (d : ℝ) < 3 := by linarith
    exact_mod_cast this
  · intro h
    have : (d : ℝ) < 3 := by exact_mod_cast h
    linarith

theorem covers_iff {d : ℕ} (hd : 0 < d) : Covers d ↔ d < 3 := by
  rw [← less_iff]
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := h (middle d)
    exact (middle_far d a b).trans_lt hab
  · intro h z
    obtain ⟨a, b, hab⟩ := near hd z
    exact ⟨a, b, hab.trans_lt h⟩

/-- `when-i-is-admitted/which-grids`. Among the four grids only that of `a + b√(-2)` has a point at
a distance less than `1` from every complex number. -/
theorem which_grids :
    Covers 2 ∧ ¬ Covers 3 ∧ ¬ Covers 5 ∧ ¬ Covers 6 ∧
    -- the notes: the least distance of the middle from the grid
    (‖middle 3 - point 3 0 0‖ = 1 ∧ ∀ a b, 1 ≤ ‖middle 3 - point 3 a b‖) ∧
    (‖middle 5 - point 5 0 0‖ = √6 / 2 ∧ ∀ a b, √6 / 2 ≤ ‖middle 5 - point 5 a b‖) ∧
    (‖middle 6 - point 6 0 0‖ = √7 / 2 ∧ ∀ a b, √7 / 2 ≤ ‖middle 6 - point 6 a b‖) ∧
    -- the explanation, for every integer `d > 0`: `√(-d)` is `√d i`, the middle of a rectangle has
    -- the distance `√(1 + d) / 2` from its four corners and no smaller one from any point of the
    -- grid, no point of the plane is farther, and `√(1 + d) / 2 < 1` exactly if `d < 3`
    ∀ d : ℕ, 0 < d → (√d * Complex.I) ^ 2 = -(d : ℂ) ∧
      (∀ a b : ℤ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        ‖middle d - point d a b‖ = √(1 + d) / 2) ∧
      (∀ a b, √(1 + d) / 2 ≤ ‖middle d - point d a b‖) ∧
      (∀ z, ∃ a b, ‖z - point d a b‖ ≤ √(1 + d) / 2) ∧
      (√(1 + d) / 2 < 1 ↔ d < 3) ∧ (Covers d ↔ d < 3) := by
  have v3 : √(1 + (3 : ℕ)) / 2 = 1 := by
    rw [show (1 + (3 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le, div_self two_ne_zero]
  have v5 : √(1 + (5 : ℕ)) / 2 = √6 / 2 := by norm_num
  have v6 : √(1 + (6 : ℕ)) / 2 = √7 / 2 := by norm_num
  refine ⟨(covers_iff (by norm_num)).mpr (by norm_num), (covers_iff (by norm_num)).not.mpr
    (by norm_num), (covers_iff (by norm_num)).not.mpr (by norm_num),
    (covers_iff (by norm_num)).not.mpr (by norm_num), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    fun d hd => ⟨root d, corners d, middle_far d, near hd, less_iff d, covers_iff hd⟩⟩
  · rw [← v3]; exact corners 3 0 0 (.inl rfl) (.inl rfl)
  · rw [← v3]; exact middle_far 3
  · rw [← v5]; exact corners 5 0 0 (.inl rfl) (.inl rfl)
  · rw [← v5]; exact middle_far 5
  · rw [← v6]; exact corners 6 0 0 (.inl rfl) (.inl rfl)
  · rw [← v6]; exact middle_far 6

/-- A sum of two squares never has the remainder `3` modulo `4`. -/
theorem never_three (x y : ℤ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have h (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    rcases Int.even_or_odd' z with ⟨k, rfl | rfl⟩ <;> ring_nf <;> omega
  have := h x
  have := h y
  omega

/-- `when-i-is-admitted/stay-prime`. Of the five prime numbers `19` and `43` are not sums of two
squares of integers, and the other three are. -/
theorem stay_prime :
    (¬ ¬ ∃ x y : ℤ, 2 = x ^ 2 + y ^ 2) ∧ (¬ ∃ x y : ℤ, 19 = x ^ 2 + y ^ 2) ∧
    (¬ ¬ ∃ x y : ℤ, 29 = x ^ 2 + y ^ 2) ∧ (¬ ∃ x y : ℤ, 43 = x ^ 2 + y ^ 2) ∧
    (¬ ¬ ∃ x y : ℤ, 37 = x ^ 2 + y ^ 2) ∧
    -- all five are prime numbers
    (∀ p ∈ ({2, 19, 29, 43, 37} : Finset ℕ), p.Prime) ∧
    -- the notes and the explanation
    ((2 : ℤ) = 1 ^ 2 + 1 ^ 2 ∧ (29 : ℤ) = 5 ^ 2 + 2 ^ 2 ∧ (37 : ℤ) = 6 ^ 2 + 1 ^ 2) ∧
    (19 % 4 = 3 ∧ 43 % 4 = 3) ∧ ∀ x y : ℤ, (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have no {n : ℤ} (h : n % 4 = 3) : ¬ ∃ x y : ℤ, n = x ^ 2 + y ^ 2 := by
    rintro ⟨x, y, rfl⟩
    exact never_three x y h
  refine ⟨not_not.mpr ⟨1, 1, by norm_num⟩, no (by norm_num), not_not.mpr ⟨5, 2, by norm_num⟩,
    no (by norm_num), not_not.mpr ⟨6, 1, by norm_num⟩, ?_, by norm_num, by norm_num, never_three⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The situation of the drill `small-pair`. -/
def Pair (p : ℕ) (a x y : ℤ) : Prop :=
  p.Prime ∧ a ^ 2 ≡ -1 [ZMOD p] ∧ ¬ (x = 0 ∧ y = 0) ∧ x ≡ a * y [ZMOD p]

theorem pair_dvd {p : ℕ} {a x y : ℤ} (h : Pair p a x y) : (p : ℤ) ∣ x ^ 2 + y ^ 2 := by
  obtain ⟨-, ha, -, hx⟩ := h
  obtain ⟨s, hs⟩ := ha.dvd
  obtain ⟨t, ht⟩ := hx.dvd
  exact ⟨-y ^ 2 * s - (a * y + x) * t, by linear_combination -y ^ 2 * hs - (a * y + x) * ht⟩

/-- `when-i-is-admitted/small-pair`. In the situation of the drill the first and the third claim are
always true, and the second and the fourth fail for `p = 13`, `a = 5` and the pair `(5, 1)`. -/
theorem small_pair :
    (∀ p a x y, Pair p a x y → (p : ℤ) ∣ x ^ 2 + y ^ 2) ∧
    (¬ ∀ p a x y, Pair p a x y → x ^ 2 + y ^ 2 = p) ∧
    (∀ p a x y, Pair p a x y → x ^ 2 + y ^ 2 < 2 * p → x ^ 2 + y ^ 2 = p) ∧
    (¬ ∀ p a x y, Pair p a x y → x ^ 2 + y ^ 2 < 2 * p) ∧
    -- the example of the explanation
    (Pair 13 5 5 1 ∧ (5 : ℤ) ^ 2 + 1 ^ 2 = 26 ∧ (26 : ℤ) = 2 * 13) ∧
    -- the two congruences of the explanation
    (∀ p a x y, Pair p a x y → x ^ 2 + y ^ 2 ≡ (a ^ 2 + 1) * y ^ 2 [ZMOD p] ∧
      (a ^ 2 + 1) * y ^ 2 ≡ 0 [ZMOD p]) ∧
    -- the last note: a suitable multiple of `p`, added to `x`, makes the sum as large as `2p`
    (∀ p a x y, Pair p a x y → ∃ k : ℤ, Pair p a (x + k * p) y ∧
      2 * p ≤ (x + k * p) ^ 2 + y ^ 2) := by
  have ex : Pair 13 5 5 1 := ⟨by norm_num, by decide, by norm_num, by decide⟩
  refine ⟨fun _ _ _ _ => pair_dvd, fun h => absurd (h _ _ _ _ ex) (by norm_num),
    fun p a x y h lt => ?_, fun h => absurd (h _ _ _ _ ex) (by norm_num),
    ⟨ex, by norm_num, by norm_num⟩, fun p a x y h => ⟨?_, ?_⟩, fun p a x y h => ?_⟩
  · obtain ⟨k, hk⟩ := pair_dvd h
    obtain ⟨hp, -, ne, -⟩ := h
    have p0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have pos : 0 < x ^ 2 + y ^ 2 := by
      rcases not_and_or.mp ne with n | n
      · have := pow_pos (abs_pos.mpr n) 2; rw [sq_abs] at this; nlinarith [sq_nonneg y]
      · have := pow_pos (abs_pos.mpr n) 2; rw [sq_abs] at this; nlinarith [sq_nonneg x]
    have k0 : 0 < k := pos_of_mul_pos_right (hk ▸ pos) p0.le
    have k2 : k < 2 := lt_of_mul_lt_mul_left (by linarith : (p : ℤ) * k < p * 2) p0.le
    rw [hk, show k = 1 by omega, mul_one]
  · have := (h.2.2.2.pow 2).add_right (y ^ 2)
    rwa [show (a * y) ^ 2 + y ^ 2 = (a ^ 2 + 1) * y ^ 2 by ring] at this
  · simpa using (h.2.1.add_right 1).mul_right (y ^ 2)
  · obtain ⟨hp, ha, ne, hx⟩ := h
    have p1 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have big : 2 * (p : ℤ) ≤ x + (|x| + 2) * p := by
      nlinarith [neg_abs_le x, abs_nonneg x]
    refine ⟨|x| + 2, ⟨hp, ha, fun ⟨e, _⟩ => by omega, ?_⟩, by nlinarith [sq_nonneg y]⟩
    exact (Int.modEq_iff_dvd.mpr ⟨-(|x| + 2), by ring⟩ : x + (|x| + 2) * p ≡ x [ZMOD p]).trans hx

/-- A Gaussian prime in the words of the drill `gaussian-primes`. -/
def GaussianPrime (z : G) : Prop :=
  z ∉ ({0, 1, -1, i, -i} : Set G) ∧ ∀ α β : G, z = α * β → α ∈ four ∨ β ∈ four

/-- This is the same as a prime element: not `0`, not a unit, and a divisor of a product only if it
divides a factor. -/
theorem gaussianPrime_iff (z : G) : GaussianPrime z ↔ Prime z := by
  let _ : UniqueFactorizationMonoid G := Arche.QuadraticNorm.unique
  have h : z ∉ ({0, 1, -1, i, -i} : Set G) ↔ z ≠ 0 ∧ ¬ IsUnit z := by
    rw [← mem_four]; simp [four]
  rw [GaussianPrime, h, ← UniqueFactorizationMonoid.irreducible_iff_prime, irreducible_iff]
  simp only [mem_four]
  refine ⟨fun a => ⟨a.1.2, fun x y e => a.2 x y e⟩, fun a => ⟨⟨?_, a.1⟩, fun _ _ e => a.2 e⟩⟩
  rintro rfl
  simpa using a.2 (mul_zero (0 : G)).symm

/-- `when-i-is-admitted/gaussian-primes`. Of the five options `2 + 3i`, `7i` and `1 + 4i` are
Gaussian primes, and `3 + 4i` and `5 + i` are not. -/
theorem gaussian_primes :
    GaussianPrime (2 + 3 * i) ∧ ¬ GaussianPrime (3 + 4 * i) ∧ GaussianPrime (7 * i) ∧
    ¬ GaussianPrime (5 + i) ∧ GaussianPrime (1 + 4 * i) ∧
    -- the notes and the explanation
    (N (2 + 3 * i) = 13 ∧ N (1 + 4 * i) = 17 ∧ Nat.Prime 13 ∧ Nat.Prime 17) ∧
    (N (3 + 4 * i) = 25 ∧ (3 + 4 * i : G) = (2 + i) ^ 2) ∧
    (N (5 + i) = 26 ∧ (5 + i : G) = (1 + i) * (3 - 2 * i)) ∧
    (7 % 4 = 3 ∧ N (7 * i) = 49 ∧ GaussianPrime 7) := by
  have pr {z : G} (h : (N z).Prime) : GaussianPrime z := (gaussianPrime_iff z).mpr (normPrime h)
  have p7 : Prime (7 : G) := by exact_mod_cast step1 (p := 7) (by norm_num) rfl
  have n13 : N (2 + 3 * i) = 13 := by decide
  have n17 : N (1 + 4 * i) = 17 := by decide
  have e1 : (3 + 4 * i : G) = (2 + i) * (2 + i) := by decide
  have e2 : (5 + i : G) = (1 + i) * (3 - 2 * i) := by decide
  refine ⟨pr (by rw [n13]; norm_num), fun h => absurd (h.2 _ _ e1) (by decide), ?_,
    fun h => absurd (h.2 _ _ e2) (by decide), pr (by rw [n17]; norm_num),
    ⟨n13, n17, by norm_num, by norm_num⟩, ⟨by decide, by decide⟩, ⟨by decide, e2⟩,
    ⟨rfl, by decide, (gaussianPrime_iff 7).mpr p7⟩⟩
  exact (gaussianPrime_iff _).mpr
    ((associated_mul_unit_right 7 i ((mem_four i).mp (by decide))).prime p7)

/-- In every factorisation of `7 + i` there are three Gaussian primes, with the norms `2`, `5`, `5`. -/
theorem norms (s : Multiset G) (hs : ∀ ρ ∈ s, Prime ρ) (a : Associated s.prod (7 + i)) :
    s.map N = {2, 5, 5} := by
  have n : (s.map N).prod = 50 := by rw [← norm_prod, norm_associated a]; decide
  have pr : ∀ m ∈ s.map N, m.Prime := by
    intro m hm
    have d : m ∣ 50 := n ▸ Multiset.dvd_prod hm
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hm
    by_cases ax : Axis ρ
    · obtain ⟨q, hq, h3, e⟩ := (axes ρ ax).mp (hs ρ hρ)
      rw [← norm_associated e, normCast] at d
      have : q ≤ 7 := by nlinarith [Nat.le_of_dvd (by norm_num) d]
      interval_cases q <;> omega
    · exact (offAxis ax).mp (hs ρ hρ)
  refine Multiset.rel_eq.mp ((UniqueFactorizationMonoid.factors_unique
    (fun m hm => (pr m hm)) (g := {2, 5, 5}) ?_ ?_).mono fun x _ y _ h => associated_iff_eq.mp h)
  · intro m hm
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_five, Nat.prime_five]
  · rw [n]; exact Associated.refl _

/-- `when-i-is-admitted/which-factorisation`. Only the second product, `(1 + i)(2 + i)²`, is `7 + i`
up to a factor `1, -1, i, -i`. -/
theorem which_factorisation :
    ¬ Times ((1 + i) * (2 + i) * (2 - i)) (7 + i) ∧ Times ((1 + i) * (2 + i) ^ 2) (7 + i) ∧
    ¬ Times ((1 + i) * (2 - i) ^ 2) (7 + i) ∧ ¬ Times ((1 + i) ^ 2 * (2 + i)) (7 + i) ∧
    -- the notes
    ((1 + i) * (2 + i) * (2 - i) : G) = 5 + 5 * i ∧ ((1 + i) * (2 - i) ^ 2 : G) = 7 - i ∧
    N ((1 + i) ^ 2 * (2 + i)) = 20 ∧
    -- the explanation: the norms of the factors in every factorisation into Gaussian primes
    (N (7 + i) = 50 ∧ 50 = 2 * 5 ^ 2 ∧ ∀ s : Multiset G, (∀ ρ ∈ s, Prime ρ) →
      Associated s.prod (7 + i) → s.map N = {2, 5, 5}) ∧
    -- `5` does not divide `7 + i`, and so not both `2 + i` and `2 - i` occur: every Gaussian prime
    -- with the norm `5` that divides `7 + i` is `2 + i` up to a unit
    (¬ (5 : G) ∣ 7 + i ∧ (5 : G) = (2 + i) * (2 - i) ∧
      ∀ ρ : G, Prime ρ → N ρ = 5 → ρ ∣ 7 + i → Associated ρ (2 + i)) ∧
    -- the division and the last equation
    ((7 + Complex.I) / (2 + Complex.I) = (15 - 5 * Complex.I) / 5 ∧
      (15 - 5 * Complex.I) / 5 = 3 - Complex.I ∧
      ((1 + i) * (2 + i) ^ 2 : G) = -1 + 7 * i ∧ (-1 + 7 * i : G) = i * (7 + i)) := by
  have c : (2 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have n5 : ¬ (5 : G) ∣ 7 + i := by
    rintro ⟨w, hw⟩
    have := congrArg Zsqrtd.im hw
    simp [i] at this
    omega
  have e5 : (5 : G) = (2 + i) * (2 - i) := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by norm_num, norms⟩, ⟨n5, e5, fun ρ hρ n d => ?_⟩, ?_, by ring, by decide,
    by decide⟩
  · have d5 : ρ ∣ (5 : G) := by
      have := conjugate ρ
      rw [n] at this
      exact ⟨star ρ, by exact_mod_cast this⟩
    have p1 : Prime (2 + i : G) := normPrime (by decide)
    have p2 : Prime (2 - i : G) := normPrime (by decide)
    rw [e5] at d5
    rcases hρ.dvd_or_dvd d5 with h | h
    · exact hρ.associated_of_dvd p1 h
    · -- `2 - i` does not divide `7 + i`
      exfalso
      obtain ⟨w, hw⟩ := (hρ.associated_of_dvd p2 h).symm.dvd.trans d
      have : (5 : G) * w = 13 + 9 * i := by rw [e5, mul_assoc, ← hw]; decide
      have := congrArg Zsqrtd.re this
      simp [i] at this
      omega
  · rw [div_eq_div_iff c (by norm_num)]; linear_combination 5 * Complex.I_sq

end Arche.Drills.Items.WhenIIsAdmitted

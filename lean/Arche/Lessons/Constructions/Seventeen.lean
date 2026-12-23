import Arche.Lessons.Constructions.Carlyle
import Arche.Lessons.Constructions.CosineSums

/-! The regular polygon with 17 sides by four circles. -/

noncomputable section
namespace Arche.Lessons.Constructions.Seventeen

open Fold Carlyle

def A : ℝ := (-1 + √17) / 2
def B : ℝ := (-1 - √17) / 2
def a : ℝ := (A + √(A^2 + 4)) / 2
def b : ℝ := (B + √(B^2 + 4)) / 2

/-- `2 cos (2πk/17)`. -/
abbrev c (k : ℤ) : ℝ := CosineSums.c 17 k

/-- Step 1, the rule for a product. -/
lemma mul (j k : ℤ) : c j * c k = c (j + k) + c (j - k) := CosineSums.c_mul 17 j k

/-- Reduction of an index modulo 17 and up to sign. -/
lemma idx (j k m : ℤ) (h : j = k + m * 17 ∨ j = -k + m * 17) : c j = c k :=
  CosineSums.c_eq 17 j k m (by exact_mod_cast h)

/-- Step 1, the sum. -/
lemma sum_eight : c 1 + c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8 = -1 := by
  have h := CosineSums.c_sum 17 (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have z : CosineSums.c 17 ((0 : ℕ) : ℤ) = 2 := by simp [CosineSums.c]
  have h9 := idx 9 8 1 (by norm_num)
  have h10 := idx 10 7 1 (by norm_num)
  have h11 := idx 11 6 1 (by norm_num)
  have h12 := idx 12 5 1 (by norm_num)
  have h13 := idx 13 4 1 (by norm_num)
  have h14 := idx 14 3 1 (by norm_num)
  have h15 := idx 15 2 1 (by norm_num)
  have h16 := idx 16 1 1 (by norm_num)
  rw [z] at h
  push_cast at h
  linarith

/-- Step 2. One product, with all indices multiplied by `k`. -/
lemma product (k : ℤ) : (c k + c (2*k) + c (4*k) + c (8*k)) * c (3*k) =
    2 * c k + c (2*k) + c (4*k) + 2 * c (5*k) + c (6*k) + c (7*k) := by
  rw [add_mul, add_mul, add_mul, mul, mul, mul, mul,
    idx (k + 3*k) (4*k) 0 (by left; ring), idx (k - 3*k) (2*k) 0 (by right; ring),
    idx (2*k + 3*k) (5*k) 0 (by left; ring), idx (2*k - 3*k) k 0 (by right; ring),
    idx (4*k + 3*k) (7*k) 0 (by left; ring), idx (4*k - 3*k) k 0 (by left; ring),
    idx (8*k + 3*k) (6*k) k (by right; ring), idx (8*k - 3*k) (5*k) 0 (by left; ring)]
  ring

/-- Step 2. The product of the two sums, by doubling the indices three times. -/
lemma product_eq : (c 1 + c 2 + c 4 + c 8) * (c 3 + c 5 + c 6 + c 7) = -4 := by
  have h1 := product 1
  have h2 := product 2
  have h4 := product 4
  have h8 := product 8
  norm_num only at h1 h2 h4 h8
  rw [idx 16 1 1 (by norm_num), idx 10 7 1 (by norm_num), idx 12 5 1 (by norm_num),
    idx 14 3 1 (by norm_num)] at h2
  rw [idx 16 1 1 (by norm_num), idx 32 2 2 (by norm_num), idx 12 5 1 (by norm_num),
    idx 20 3 1 (by norm_num), idx 24 7 1 (by norm_num), idx 28 6 2 (by norm_num)] at h4
  rw [idx 16 1 1 (by norm_num), idx 32 2 2 (by norm_num), idx 64 4 4 (by norm_num),
    idx 24 7 1 (by norm_num), idx 40 6 2 (by norm_num), idx 48 3 3 (by norm_num),
    idx 56 5 3 (by norm_num)] at h8
  linear_combination h1 + h2 + h4 + h8 + 4 * sum_eight

lemma antitone {j k : ℤ} (hj : 0 ≤ j) (h : j < k) (hk : 2 * k ≤ 17) : c k < c j := by
  have pos := Real.pi_pos
  have h0 : (0 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (j : ℝ) < k := by exact_mod_cast h
  have h2 : 2 * (k : ℝ) ≤ 17 := by exact_mod_cast hk
  unfold c CosineSums.c
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * j / (17 : ℕ))
    (y := 2 * Real.pi * k / (17 : ℕ)) (by positivity)
    (by push_cast; rw [div_le_iff₀ (by norm_num)]; nlinarith)
    (by push_cast; gcongr)
  linarith

lemma four_pos : 0 < c 4 := by
  have pos := Real.pi_pos
  have := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * (4 : ℤ) / (17 : ℕ))
    ⟨by push_cast; linarith, by push_cast; linarith⟩
  unfold c CosineSums.c
  linarith

lemma two_large : √2 < c 2 := by
  have pos := Real.pi_pos
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * (2 : ℤ) / (17 : ℕ))
    (y := Real.pi / 4) (by positivity) (by linarith) (by push_cast; linarith)
  rw [Real.cos_pi_div_four] at this
  unfold c CosineSums.c
  linarith

lemma A_root : A^2 + A - 4 = 0 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  unfold A; linear_combination this / 4

lemma sums : A + B = -1 := by unfold A B; ring

lemma prods : A * B = -4 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  unfold A B; linear_combination -this / 4

lemma signs : 0 < A ∧ B < 0 := by
  have : 1 < √17 := by rw [Real.lt_sqrt] <;> norm_num
  unfold A B
  constructor <;> linarith

/-- Step 2. The two sums are `A` and `B`. -/
lemma step_two : c 1 + c 2 + c 4 + c 8 = A ∧ c 3 + c 5 + c 6 + c 7 = B := by
  have s := sum_eight
  have p := product_eq
  have h1 := antitone (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 := two_large
  have h4 := four_pos
  have h8 : -2 ≤ c 8 := by
    unfold c CosineSums.c; linarith [Real.neg_one_le_cos (2 * Real.pi * (8 : ℤ) / (17 : ℕ))]
  have r : 1 < √2 := by rw [Real.lt_sqrt] <;> norm_num
  have pos : 0 < c 1 + c 2 + c 4 + c 8 := by linarith
  have e : (c 1 + c 2 + c 4 + c 8 - A) * (c 1 + c 2 + c 4 + c 8 - B) = 0 := by
    linear_combination (-(c 1 + c 2 + c 4 + c 8)) * sums + prods - p +
      (c 1 + c 2 + c 4 + c 8) * s
  obtain h | h := mul_eq_zero.mp e
  · exact ⟨by linarith, by linarith [sums]⟩
  · linarith [signs.2]

/-- The positive root of `x² - S x - 1 = 0`. -/
lemma positive_root {x y S : ℝ} (hx : 0 < x) (p : x * y = -1) (s : x + y = S) :
    x = (S + √(S^2 + 4)) / 2 := by
  have hy : y < 0 := by
    by_contra! h
    linarith [mul_nonneg hx.le h]
  have : √(S^2 + 4) = x - y := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by linarith), ← s]
    linear_combination 4 * p
  rw [this, ← s]; ring

/-- Step 3. -/
lemma step_three : c 1 + c 4 = a ∧ c 3 + c 5 = b ∧ c 1 * c 4 = b ∧
    (c 1 + c 4) * (c 2 + c 8) = -1 ∧ (c 3 + c 5) * (c 6 + c 7) = -1 := by
  have s := sum_eight
  have h1 := antitone (j := 1) (k := 4) (by norm_num) (by norm_num) (by norm_num)
  have h4 := four_pos
  have p1 : (c 1 + c 4) * (c 2 + c 8) = -1 := by
    rw [add_mul, mul_add, mul_add, mul, mul, mul, mul]
    norm_num only
    rw [idx (-1) 1 0 (by norm_num), idx 9 8 1 (by norm_num), idx (-7) 7 0 (by norm_num),
      idx 12 5 1 (by norm_num), idx (-4) 4 0 (by norm_num)]
    linarith
  have p2 : (c 3 + c 5) * (c 6 + c 7) = -1 := by
    rw [add_mul, mul_add, mul_add, mul, mul, mul, mul]
    norm_num only
    rw [idx 9 8 1 (by norm_num), idx (-3) 3 0 (by norm_num), idx 10 7 1 (by norm_num),
      idx (-4) 4 0 (by norm_num), idx 11 6 1 (by norm_num), idx (-1) 1 0 (by norm_num),
      idx 12 5 1 (by norm_num), idx (-2) 2 0 (by norm_num)]
    linarith
  have q : c 1 * c 4 = c 3 + c 5 := by
    rw [mul]
    norm_num only
    rw [idx (-3) 3 0 (by norm_num), add_comm]
  have pos : 0 < c 3 + c 5 := q ▸ mul_pos (h4.trans h1) h4
  have hb : c 3 + c 5 = b := positive_root pos p2 (by rw [← step_two.2]; ring)
  exact ⟨positive_root (by linarith) p1 (by rw [← step_two.1]; ring), hb, q.trans hb, p1, p2⟩

lemma first : c 1 = 2 * Real.cos (2 * Real.pi / 17) := by simp [c, CosineSums.c]

/-- Step 4. The formula of Gauss. -/
lemma formula : 2 * Real.cos (2 * Real.pi / 17) = (a + √(a^2 - 4*b)) / 2 := by
  obtain ⟨s, -, p, -, -⟩ := step_three
  have h1 := antitone (j := 1) (k := 4) (by norm_num) (by norm_num) (by norm_num)
  have nonneg : 0 ≤ a^2 - 4*b := by
    rw [← s, ← p]; nlinarith [sq_nonneg (c 1 - c 4)]
  have : √(a^2 - 4*b) = c 1 - c 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq nonneg (by linarith), ← s, ← p]
    ring
  rw [this, ← s, ← first]; ring

/-- If the product of two numbers is -1, the circle marks the positive one as the positive number. -/
lemma marks_positive {x y S : ℝ} (hx : 0 < x) (p : x * y = -1) (s : x + y = S) (z : ℝ) :
    (!₂[z, 0] ∈ circle S (-1) ∧ 0 < z) ↔ z = x := by
  rw [mem_circle, ← s]
  constructor
  · rintro ⟨h, hz⟩
    have e : (z - x) * (z - y) = 0 := by linear_combination h + p
    obtain h | h := mul_eq_zero.mp e
    · linarith
    · have : y < 0 := by
        by_contra! h
        linarith [mul_nonneg hx.le h]
      linarith
  · rintro rfl
    exact ⟨by linear_combination -p, hx⟩

/-- geo.constructions.seventeen.proof. The formula, and what the four circles mark. -/
theorem seventeen :
    2 * Real.cos (2 * Real.pi / 17) = (a + √(a^2 - 4*b)) / 2 ∧
    ((∀ x : ℝ, !₂[x, 0] ∈ circle (-1) (-4) ↔ x = A ∨ x = B) ∧ 0 < A ∧ B < 0) ∧
    (∀ x : ℝ, (!₂[x, 0] ∈ circle A (-1) ∧ 0 < x) ↔ x = a) ∧
    (∀ x : ℝ, (!₂[x, 0] ∈ circle B (-1) ∧ 0 < x) ↔ x = b) ∧
    ((∀ x : ℝ, !₂[x, 0] ∈ circle a b ↔
        x = 2 * Real.cos (2 * Real.pi / 17) ∨ x = 2 * Real.cos (8 * Real.pi / 17)) ∧
      2 * Real.cos (8 * Real.pi / 17) < 2 * Real.cos (2 * Real.pi / 17)) := by
  obtain ⟨sa, sb, p, pa, pb⟩ := step_three
  obtain ⟨tA, tB⟩ := step_two
  have h1 := antitone (j := 1) (k := 4) (by norm_num) (by norm_num) (by norm_num)
  have h4 := four_pos
  have four : c 4 = 2 * Real.cos (8 * Real.pi / 17) := by
    unfold c CosineSums.c; congr 2; push_cast; ring
  have bpos : 0 < c 3 + c 5 := by rw [sb, ← p]; exact mul_pos (h4.trans h1) h4
  refine ⟨formula, ⟨fun x => ?_, signs⟩, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · rw [mem_circle, ← sub_eq_zero (b := A), ← sub_eq_zero (b := B), ← mul_eq_zero]
    rw [show (x - A) * (x - B) = x^2 - (A + B) * x + A * B by ring, sums, prods]
  · rw [← sa]
    exact marks_positive (by linarith) pa (by rw [← tA]; ring) x
  · rw [← sb]
    exact marks_positive bpos pb (by rw [← tB]; ring) x
  · rw [mem_circle, ← first, ← four, ← sub_eq_zero (b := c 1), ← sub_eq_zero (b := c 4),
      ← mul_eq_zero, ← sa, ← p,
      show (x - c 1) * (x - c 4) = x^2 - (c 1 + c 4) * x + c 1 * c 4 by ring]
  · rwa [← first, ← four]

end Arche.Lessons.Constructions.Seventeen

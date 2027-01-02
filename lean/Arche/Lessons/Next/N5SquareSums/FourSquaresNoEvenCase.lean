import Arche.Lessons.SumsOfSquares.FourSquares
import Arche.Lessons.Next.N5SquareSums.MinusOne

/-! # Four squares: a descent that needs no separate step for even multiples -/

namespace Arche.Lessons.Next.N5SquareSums.FourSquaresNoEvenCase
open Finset

/-- A sum of four squares of integers. -/
def Four (n : ℤ) : Prop := ∃ x : Fin 4 → ℤ, n = ∑ j, x j ^ 2

/-- Euler's identity: products of sums of four squares are sums of four squares. -/
theorem four_mul {m n : ℤ} (hm : Four m) (hn : Four n) : Four (m * n) := by
  obtain ⟨x, rfl⟩ := hm
  obtain ⟨y, rfl⟩ := hn
  simp only [Fin.sum_univ_four]
  rw [SumsOfSquares.FourSquares.euler]
  exact ⟨![_, _, _, _], by simp [Fin.sum_univ_four]; rfl⟩

/-- Step 1. The odd primes are enough. -/
theorem step1 (pr : ∀ p : ℕ, p.Prime → p ≠ 2 → Four p) (n : ℕ) : Four n := by
  induction n using Nat.recOnMul with
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨![1, 0, 0, 0], by simp [Fin.sum_univ_four]⟩
  | prime p hp =>
    by_cases h : p = 2
    · subst h; exact ⟨![1, 1, 0, 0], by simp [Fin.sum_univ_four]⟩
    · exact pr p hp h
  | mul m n hm hn => rw [Nat.cast_mul]; exact four_mul hm hn

/-- Step 2. A first multiple, smaller than `p²`. -/
theorem step2 {p : ℕ} (hp : p.Prime) (odd : p ≠ 2) :
    ∃ m : ℕ, 1 ≤ m ∧ m < p ∧ Four ((m : ℤ) * p) := by
  obtain ⟨a, b, m, -, -, h1, h2, e⟩ := MinusOne.minus_one hp odd
  refine ⟨m.toNat, by omega, by omega, ![a, b, 1, 0], ?_⟩
  rw [Int.toNat_of_nonneg (by omega), ← e]
  simp [Fin.sum_univ_four]

/-- With `1 < m < p`, the square of `m` does not divide `mp`. -/
theorem no_square {m p : ℕ} (hp : p.Prime) (h1 : 1 < m) (h2 : m < p) :
    ¬ (m : ℤ) ^ 2 ∣ (m : ℤ) * p := by
  intro h
  rw [sq] at h
  have : m ∣ p := by exact_mod_cast Int.dvd_of_mul_dvd_mul_left (by omega : (m : ℤ) ≠ 0) h
  rcases (Nat.dvd_prime hp).mp this with h | h <;> omega

/-- The smallest remainder modulo `m`. -/
theorem small_remainder {m : ℕ} (hm : 1 < m) (x : ℤ) :
    ∃ y : ℤ, (m : ℤ) ∣ x - y ∧ 2 * |y| ≤ m := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨(x : ZMod m).valMinAbs, ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  · have := ZMod.natAbs_valMinAbs_le (x : ZMod m)
    rw [Int.abs_eq_natAbs]
    omega

theorem four_sq_le {y m : ℤ} (h : 2 * |y| ≤ m) : 4 * y ^ 2 ≤ m ^ 2 := by
  rw [← sq_abs y]; nlinarith [abs_nonneg y]

/-- Step 3. The four smallest remainders and their sum of squares `m m'` with `1 ≤ m' ≤ m`. -/
theorem step3 {m p : ℕ} (hp : p.Prime) (h1 : 1 < m) (h2 : m < p) (x : Fin 4 → ℤ)
    (e : (m : ℤ) * p = ∑ j, x j ^ 2) :
    ∃ (y : Fin 4 → ℤ) (m' : ℕ), (∀ j, (m : ℤ) ∣ x j - y j) ∧ (∀ j, 2 * |y j| ≤ m) ∧
      ∑ j, y j ^ 2 = (m : ℤ) * m' ∧ 1 ≤ m' ∧ m' ≤ m := by
  choose y hy small using fun j => small_remainder h1 (x j)
  have mpos : (0 : ℤ) < m := by omega
  -- the sum is divisible by `m`, because `∑ x_j²` is
  have d : (m : ℤ) ∣ ∑ j, y j ^ 2 := by
    have : (m : ℤ) ∣ ∑ j, (x j ^ 2 - y j ^ 2) :=
      dvd_sum fun j _ => (hy j).trans (sub_dvd_pow_sub_pow _ _ 2)
    rw [sum_sub_distrib, ← e] at this
    exact (dvd_sub_right (dvd_mul_right _ _)).mp this
  obtain ⟨r, hr⟩ := d
  -- the sum is at most `4 (m/2)²`
  have le : r ≤ m := by
    have : ∑ j, 4 * y j ^ 2 ≤ ∑ _j : Fin 4, (m : ℤ) ^ 2 :=
      sum_le_sum fun j _ => four_sq_le (small j)
    rw [← mul_sum, hr] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left (by push_cast at this; linarith : (m : ℤ) * r ≤ m * m) mpos
  have nn : 0 ≤ r := nonneg_of_mul_nonneg_right
    (by rw [← hr]; exact sum_nonneg fun j _ => sq_nonneg _ : 0 ≤ (m : ℤ) * r) mpos
  -- the sum is not `0`
  have ne : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    have zero (j) : y j = 0 := pow_eq_zero_iff two_ne_zero |>.mp
      ((sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hr j (mem_univ j))
    refine no_square hp h1 h2 ?_
    rw [e]
    exact dvd_sum fun j _ => pow_dvd_pow_of_dvd (by simpa [zero j] using hy j) 2
  exact ⟨y, r.toNat, hy, small, by rw [Int.toNat_of_nonneg nn, hr], by omega, by omega⟩

/-- Step 4. The multiple does not stay the same: four odd squares have the sum `4` modulo `8`. -/
theorem step4 {m p : ℕ} (hp : p.Prime) (h1 : 1 < m) (h2 : m < p) (x y : Fin 4 → ℤ)
    (e : (m : ℤ) * p = ∑ j, x j ^ 2) (hy : ∀ j, (m : ℤ) ∣ x j - y j)
    (small : ∀ j, 2 * |y j| ≤ m) : ∑ j, y j ^ 2 ≠ (m : ℤ) * m := by
  intro s
  -- all `|y_j|` are `m/2`
  have all (j) : 4 * y j ^ 2 = (m : ℤ) ^ 2 := by
    have := (sum_eq_sum_iff_of_le fun j (_ : j ∈ univ) => four_sq_le (small j)).mp
      (by rw [← mul_sum, s]; simp; ring) j (mem_univ j)
    exact this
  have half (j) : 2 * |y j| = m := by
    have : (2 * |y j|) ^ 2 = (m : ℤ) ^ 2 := by rw [mul_pow, sq_abs, ← all j]; norm_num
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp this
  obtain ⟨h, hh⟩ : ∃ h : ℤ, (m : ℤ) = 2 * h := ⟨_, (half 0).symm⟩
  -- `x_j = (m/2) w_j` with odd `w_j`
  have w (j) : ∃ w : ℤ, x j = h * w ∧ w % 2 = 1 := by
    obtain ⟨c, hc⟩ := hy j
    rw [hh] at hc
    have hj := half j
    rcases abs_cases (y j) with ⟨a, -⟩ | ⟨a, -⟩
    · exact ⟨2 * c + 1, by
        have : y j = h := by omega
        rw [this] at hc; linear_combination hc, by omega⟩
    · exact ⟨2 * c - 1, by
        have : y j = -h := by omega
        rw [this] at hc; linear_combination hc, by omega⟩
  choose w hw odd using w
  have sq8 (j) : w j ^ 2 % 8 = 1 := by
    obtain ⟨k, hk⟩ := Int.odd_iff.mpr (odd j)
    obtain ⟨l, hl⟩ := Int.even_mul_succ_self k
    rw [show w j ^ 2 = 8 * l + 1 by rw [hk]; linear_combination 4 * hl]
    omega
  have mod8 : (∑ j, w j ^ 2) % 8 = 4 := by
    have a := sq8 0; have b := sq8 1; have c := sq8 2; have d := sq8 3
    rw [Fin.sum_univ_four]; omega
  obtain ⟨c, hc⟩ : (4 : ℤ) ∣ ∑ j, w j ^ 2 := by omega
  refine no_square hp h1 h2 ⟨c, ?_⟩
  calc (m : ℤ) * p = h ^ 2 * ∑ j, w j ^ 2 := by
        rw [e, mul_sum]; exact sum_congr rfl fun j _ => by rw [hw j]; ring
    _ = _ := by rw [hc, hh]; ring

/-- Step 5. Euler's identity makes `m' p` a sum of four squares. -/
theorem step5 {m m' p : ℕ} (h1 : 1 < m) (x y : Fin 4 → ℤ)
    (e : (m : ℤ) * p = ∑ j, x j ^ 2) (hy : ∀ j, (m : ℤ) ∣ x j - y j)
    (s : ∑ j, y j ^ 2 = (m : ℤ) * m') : Four ((m' : ℤ) * p) := by
  have E := SumsOfSquares.FourSquares.euler (x 0) (x 1) (x 2) (x 3) (y 0) (-y 1) (-y 2) (-y 3)
  rw [Fin.sum_univ_four] at e s
  rw [show y 0 ^ 2 + (-y 1) ^ 2 + (-y 2) ^ 2 + (-y 3) ^ 2 = (m : ℤ) * m' by rw [← s]; ring,
    ← e] at E
  -- modulo `m` each `y_j` can be replaced by `x_j`
  have cong (j) : (y j : ZMod m) = x j :=
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (hy j))
  have zero : (x 0 : ZMod m) ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod m) e.symm
    push_cast at this
    simpa using this
  have z1 : (m : ℤ) ∣ x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    simp only [cong]; linear_combination zero
  have z2 : (m : ℤ) ∣ -(x 0 * y 1) + x 1 * y 0 - x 2 * y 3 + x 3 * y 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    simp only [cong]; ring
  have z3 : (m : ℤ) ∣ -(x 0 * y 2) + x 1 * y 3 + x 2 * y 0 - x 3 * y 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    simp only [cong]; ring
  have z4 : (m : ℤ) ∣ -(x 0 * y 3) - x 1 * y 2 + x 2 * y 1 + x 3 * y 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    simp only [cong]; ring
  obtain ⟨a, ha⟩ := z1
  obtain ⟨b, hb⟩ := z2
  obtain ⟨c, hc⟩ := z3
  obtain ⟨d, hd⟩ := z4
  refine ⟨![a, b, c, d], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val]
  apply mul_left_cancel₀ (pow_ne_zero 2 (by omega : (m : ℤ) ≠ 0))
  calc (m : ℤ) ^ 2 * (m' * p) = m * p * (m * m') := by ring
    _ = (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 +
        (-(x 0 * y 1) + x 1 * y 0 - x 2 * y 3 + x 3 * y 2) ^ 2 +
        (-(x 0 * y 2) + x 1 * y 3 + x 2 * y 0 - x 3 * y 1) ^ 2 +
        (-(x 0 * y 3) - x 1 * y 2 + x 2 * y 1 + x 3 * y 0) ^ 2 := by rw [E]; ring
    _ = _ := by rw [ha, hb, hc, hd]; ring

/-- nt.squares.four-squares.proof-descent-without-even-case -/
theorem four_squares (n : ℤ) (hn : 0 ≤ n) :
    ∃ x₁ x₂ x₃ x₄ : ℤ, n = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 := by
  classical
  suffices h : Four n by
    obtain ⟨x, hx⟩ := h
    exact ⟨x 0, x 1, x 2, x 3, by rw [hx, Fin.sum_univ_four]⟩
  lift n to ℕ using hn
  refine step1 (fun p hp odd => ?_) n
  obtain ⟨m₀, h₀, h₀', f₀⟩ := step2 hp odd
  have ex : ∃ m : ℕ, 1 ≤ m ∧ Four ((m : ℤ) * p) := ⟨m₀, h₀, f₀⟩
  let m := Nat.find ex
  obtain ⟨pos, f⟩ : 1 ≤ m ∧ Four ((m : ℤ) * p) := Nat.find_spec ex
  have least {r : ℕ} (h : 1 ≤ r) (h' : Four ((r : ℤ) * p)) : m ≤ r := Nat.find_min' ex ⟨h, h'⟩
  have lt : m < p := (least h₀ f₀).trans_lt h₀'
  rcases pos.eq_or_lt with one | big
  · rw [← one] at f; simpa using f
  · obtain ⟨x, e⟩ := f
    obtain ⟨y, m', hy, small, s, lo, hi⟩ := step3 hp big lt x e
    have ne : m' ≠ m := by
      rintro h; rw [h] at s; exact step4 hp big lt x y e hy small s
    exact absurd (least lo (step5 big x y e hy s)) (by omega)

/-- The remark on `p = 31`. -/
theorem remark : (4 : ℤ) ^ 2 + 13 ^ 2 + 1 ^ 2 + 0 ^ 2 = 6 * 31 ∧
    ((6 : ℤ) ∣ 4 - -2 ∧ (6 : ℤ) ∣ 13 - 1 ∧ (6 : ℤ) ∣ 1 - 1 ∧ (6 : ℤ) ∣ 0 - 0) ∧
    (-2 : ℤ) ^ 2 + 1 ^ 2 + 1 ^ 2 + 0 ^ 2 = 6 * 1 ∧
    (31 : ℤ) = 1 ^ 2 + 5 ^ 2 + 2 ^ 2 + 1 ^ 2 := by decide

end Arche.Lessons.Next.N5SquareSums.FourSquaresNoEvenCase

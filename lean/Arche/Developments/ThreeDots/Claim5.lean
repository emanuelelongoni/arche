import Arche.Lessons.First.W1Numbers.Reals

set_option autoImplicit false

namespace Arche.Developments.ThreeDots.Claim5

open Arche.Lessons.First.W1Numbers.Reals

/-!
Certificate for the claim `m5` of `dev.set.numbers.reals.three-dots`: the problem
"Two lists, one number". `IsCauchy`, `IsNull` and the class `cls x _` are those of the certificate of
`set.numbers.reals-work`.
-/

/-- Numerator and denominator of the list of the third part: from `(p, q)` to `(p + 2q, p + q)`,
beginning with `(1, 1)`. -/
def pair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => ((pair n).1 + 2 * (pair n).2, (pair n).1 + (pair n).2)

/-- The fractions `1/1, 3/2, 7/5, ...`. -/
def frac (n : ℕ) : ℚ := (pair n).1 / (pair n).2

/-- The hint: the second factor of `x² - y² = (x - y)(x + y)` is at least `2`. -/
theorem half {x y : ℚ} (hx : 1 ≤ x) (hy : 1 ≤ y) : |x - y| ≤ 1 / 2 * |x ^ 2 - y ^ 2| := by
  have e : |x ^ 2 - y ^ 2| = |x - y| * (x + y) := by
    rw [sq_sub_sq, mul_comm, abs_mul, abs_of_pos (show 0 < x + y by linarith)]
  rw [e]
  nlinarith [abs_nonneg (x - y)]

theorem settles {x : ℕ → ℚ} (hx : ∀ n, 1 ≤ x n) (h : IsNull fun n => x n ^ 2 - 2) :
    IsCauchy x := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun m hm n hn => (half (hx m) (hx n)).trans_lt ?_⟩
  have h1 := abs_lt.1 (hN m hm)
  have h2 := abs_lt.1 (hN n hn)
  have : |x m ^ 2 - x n ^ 2| < 2 * ε := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

theorem same {x y : ℕ → ℚ} (hx : ∀ n, 1 ≤ x n) (hy : ∀ n, 1 ≤ y n)
    (h : IsNull fun n => x n ^ 2 - 2) (k : IsNull fun n => y n ^ 2 - 2) :
    IsNull fun n => x n - y n := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  obtain ⟨M, hM⟩ := k ε hε
  refine ⟨max N M, fun n hn => (half (hx n) (hy n)).trans_lt ?_⟩
  have h1 := abs_lt.1 (hN n (le_of_max_le_left hn))
  have h2 := abs_lt.1 (hM n (le_of_max_le_right hn))
  have : |x n ^ 2 - y n ^ 2| < 2 * ε := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

theorem square {x : ℕ → ℚ} (hx : IsCauchy x) (h : IsNull fun n => x n ^ 2 - 2) :
    cls x hx * cls x hx = 2 := by
  have e : (2 : R) = cls (fun _ => 2) (cauchy_const 2) := (map_ofNat ι 2).symm
  rw [e, cls_mul, cls_eq_iff]
  simpa only [← sq] using h

theorem pair_large (n : ℕ) : n + 1 ≤ (pair n).2 ∧ (pair n).2 ≤ (pair n).1 := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih => simp only [pair]; omega

/-- The hint of the third part. -/
theorem flip (p q : ℤ) : (p + 2 * q) ^ 2 - 2 * (p + q) ^ 2 = -(p ^ 2 - 2 * q ^ 2) := by ring

theorem pair_norm (n : ℕ) :
    ((pair n).1 : ℤ) ^ 2 - 2 * ((pair n).2 : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    simp only [pair]
    push_cast
    rw [flip, ih, pow_succ (-1 : ℤ) (n + 1)]; ring

theorem frac_sq (n : ℕ) : frac n ^ 2 - 2 = (-1) ^ (n + 1) / ((pair n).2 : ℚ) ^ 2 := by
  have q : ((pair n).2 : ℚ) ≠ 0 := by
    have := (pair_large n).1
    exact_mod_cast (by omega : (pair n).2 ≠ 0)
  have h : ((pair n).1 : ℚ) ^ 2 - 2 * ((pair n).2 : ℚ) ^ 2 = (-1) ^ (n + 1) := by
    exact_mod_cast pair_norm n
  rw [frac, ← h]; field_simp

theorem frac_ge (n : ℕ) : 1 ≤ frac n := by
  have h := pair_large n
  have q : (0 : ℚ) < (pair n).2 := by exact_mod_cast (by omega : 0 < (pair n).2)
  rw [frac, one_le_div q]
  exact_mod_cast h.2

theorem frac_null : IsNull fun n => frac n ^ 2 - 2 := by
  intro ε hε
  obtain ⟨N, hN⟩ := small_fraction hε
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN n hn)⟩
  have q : (n : ℚ) + 1 ≤ (pair n).2 := by exact_mod_cast (pair_large n).1
  have p : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  simp only [frac_sq]
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (sq_nonneg _)]
  exact one_div_le_one_div_of_le p (by nlinarith)

theorem decimal {x : ℚ} {n : ℕ} (h1 : 1 ≤ x) (h2 : x ^ 2 ≤ 2) (h3 : 2 < (x + 1 / 10 ^ n) ^ 2) :
    0 ≤ 2 - x ^ 2 ∧ 2 - x ^ 2 < (2 * x + 1) / 10 ^ n ∧ (2 * x + 1) / 10 ^ n < 5 / 10 ^ n := by
  have p : (0 : ℚ) < 1 / 10 ^ n := by positivity
  have q : (1 : ℚ) / 10 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have x2 : x < 2 := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [div_eq_mul_one_div]; nlinarith
  · gcongr; linarith

theorem decimal_null {r : ℕ → ℚ} (h : ∀ n, 1 ≤ r n ∧ r n ^ 2 ≤ 2 ∧ 2 < (r n + 1 / 10 ^ n) ^ 2) :
    IsNull fun n => r n ^ 2 - 2 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 5 by positivity)
    (show (1 / 10 : ℚ) < 1 by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have a := decimal (h n).1 (h n).2.1 (h n).2.2
  have b : (1 / 10 : ℚ) ^ n ≤ (1 / 10) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have c : (5 : ℚ) / 10 ^ n = 5 * (1 / 10) ^ n := by rw [one_div_pow]; ring
  have d := a.2.1.trans a.2.2
  simp only
  rw [abs_sub_comm, abs_of_nonneg a.1]
  linarith

/-- The claim `m5`. -/
theorem certificate :
    -- parts 1 and 2
    (∀ x y : ℕ → ℚ, (∀ n, 1 ≤ x n) → (∀ n, 1 ≤ y n) → (IsNull fun n => x n ^ 2 - 2) →
      (IsNull fun n => y n ^ 2 - 2) →
      (∀ m n, |x m - x n| ≤ 1 / 2 * |x m ^ 2 - x n ^ 2|) ∧ (IsNull fun n => x n - y n) ∧
      ∃ (hx : IsCauchy x) (hy : IsCauchy y), cls x hx = cls y hy ∧ cls x hx * cls x hx = 2) ∧
    -- part 3: the list that begins with `1/1` and goes from `p/q` to `(p + 2q)/(p + q)`
    pair 0 = (1, 1) ∧
    (∀ n, pair (n + 1) = ((pair n).1 + 2 * (pair n).2, (pair n).1 + (pair n).2)) ∧
    (∀ n, 1 ≤ (pair n).2 ∧ (pair n).2 < (pair (n + 1)).2 ∧
      ((pair n).1 : ℤ) ^ 2 - 2 * ((pair n).2 : ℤ) ^ 2 = (-1) ^ (n + 1) ∧
      1 ≤ ((pair n).1 / (pair n).2 : ℚ) ∧
      ((pair n).1 / (pair n).2 : ℚ) ^ 2 - 2 = (-1) ^ (n + 1) / ((pair n).2 : ℚ) ^ 2) ∧
    (IsNull fun n => ((pair n).1 / (pair n).2 : ℚ) ^ 2 - 2) ∧
    -- the estimate for the decimals
    (∀ (x : ℚ) (n : ℕ), 1 ≤ x → x ^ 2 ≤ 2 → 2 < (x + 1 / 10 ^ n) ^ 2 →
      0 ≤ 2 - x ^ 2 ∧ 2 - x ^ 2 < (2 * x + 1) / 10 ^ n ∧ 2 - x ^ 2 < 5 / 10 ^ n) ∧
    -- so the two lists are one real number, with the square `2`
    ∀ r : ℕ → ℚ, (∀ n, 1 ≤ r n ∧ r n ^ 2 ≤ 2 ∧ 2 < (r n + 1 / 10 ^ n) ^ 2) →
      ∃ (hf : IsCauchy fun n => ((pair n).1 / (pair n).2 : ℚ)) (hr : IsCauchy r),
        cls _ hf = cls r hr ∧ cls r hr * cls r hr = 2 := by
  refine ⟨fun x y hx hy h k => ⟨fun m n => half (hx m) (hx n), same hx hy h k, settles hx h,
    settles hy k, (cls_eq_iff _ _).2 (same hx hy h k), square _ h⟩, rfl, fun _ => rfl, fun n => ?_,
    frac_null, fun x n h1 h2 h3 => ?_, fun r h => ?_⟩
  · have h := pair_large n
    exact ⟨by omega, by simp only [pair]; omega, pair_norm n, frac_ge n, frac_sq n⟩
  · have a := decimal h1 h2 h3
    exact ⟨a.1, a.2.1, a.2.1.trans a.2.2⟩
  · have hr := decimal_null h
    exact ⟨settles frac_ge frac_null, settles (fun n => (h n).1) hr,
      (cls_eq_iff _ _).2 (same frac_ge (fun n => (h n).1) frac_null hr), square _ hr⟩

end Arche.Developments.ThreeDots.Claim5

import Mathlib.NumberTheory.Dioph
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The powers form a Diophantine set: finding the index of a solution of Pell's equation. Of
Mathlib only the rules for Diophantine sets are used, not its version of the theorem and none of
its lemmas on Pell's equation. -/
namespace Arche.Lessons.MachinesAndEquations.Pell

/-- The pair `(x_n(a), y_n(a))`. -/
def xy (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (a * (xy a n).1 + (a ^ 2 - 1) * (xy a n).2, a * (xy a n).2 + (xy a n).1)
def X (a : ℤ) (n : ℕ) : ℤ := (xy a n).1
def Y (a : ℤ) (n : ℕ) : ℤ := (xy a n).2

/-- The equation by which the pairs are given. -/
theorem powers (a : ℤ) (ha : 2 ≤ a) (n : ℕ) : (X a n : ℝ) + Y a n * √((a : ℝ) ^ 2 - 1) =
    ((a : ℝ) + √((a : ℝ) ^ 2 - 1)) ^ n := by
  have h : √((a : ℝ) ^ 2 - 1) ^ 2 = (a : ℝ) ^ 2 - 1 := Real.sq_sqrt (by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith)
  induction n with
  | zero => simp [X, Y, xy]
  | succ n ih =>
    rw [pow_succ _ n, ← ih]
    simp only [X, Y, xy]
    push_cast
    linear_combination (-((xy a n).2 : ℝ)) * h

/-! ### Step 1: rules for the solutions -/
section
variable (a : ℤ)

@[simp] lemma X_zero : X a 0 = 1 := rfl
@[simp] lemma Y_zero : Y a 0 = 0 := rfl
lemma X_succ (n : ℕ) : X a (n + 1) = a * X a n + (a ^ 2 - 1) * Y a n := rfl
lemma Y_succ (n : ℕ) : Y a (n + 1) = a * Y a n + X a n := rfl
@[simp] lemma X_one : X a 1 = a := by rw [X_succ]; simp
@[simp] lemma Y_one : Y a 1 = 1 := by rw [Y_succ]; simp

lemma pell (n : ℕ) : X a n ^ 2 - (a ^ 2 - 1) * Y a n ^ 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [X_succ, Y_succ]; linear_combination ih

lemma add (m n : ℕ) : X a (m + n) = X a m * X a n + (a ^ 2 - 1) * Y a m * Y a n ∧
    Y a (m + n) = X a m * Y a n + X a n * Y a m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, X_succ, Y_succ, X_succ, Y_succ, ih.1, ih.2]
    constructor <;> ring

lemma sub (m n : ℕ) (h : n ≤ m) : X a (m - n) = X a m * X a n - (a ^ 2 - 1) * Y a m * Y a n ∧
    Y a (m - n) = X a n * Y a m - X a m * Y a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, (add a n k).1, (add a n k).2]
  have := pell a n
  constructor
  · linear_combination (-X a k) * this
  · linear_combination (-Y a k) * this

lemma two (n : ℕ) : X a (n + 2) = 2 * a * X a (n + 1) - X a n ∧
    Y a (n + 2) = 2 * a * Y a (n + 1) - Y a n := by
  rw [X_succ a (n + 1), Y_succ a (n + 1), X_succ a n, Y_succ a n]
  constructor <;> ring

lemma coprime (n : ℕ) : IsCoprime (X a n) (Y a n) :=
  ⟨X a n, -(a ^ 2 - 1) * Y a n, by linear_combination pell a n⟩

lemma Y_double (n : ℕ) : Y a (2 * n) = 2 * X a n * Y a n := by
  rw [two_mul, (add a n n).2]; ring

lemma pair_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (h : ∀ n, P n → P (n + 1) → P (n + 2)) (n : ℕ) : P n := by
  have : P n ∧ P (n + 1) := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, h n ih.1 ih.2⟩
  exact this.1

lemma Y_mod (n : ℕ) : a - 1 ∣ Y a n - n := by
  induction n using pair_induction with
  | h0 => simp
  | h1 => simp
  | h n h h' =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨d, hd⟩ := h'
    refine ⟨2 * a * d - c + 2 * (n + 1), ?_⟩
    rw [(two a n).2]; push_cast at hd ⊢
    linear_combination 2 * a * hd - hc

lemma X_mod (b c : ℤ) (h : c ∣ a - b) (n : ℕ) : c ∣ X a n - X b n := by
  obtain ⟨e, he⟩ := h
  induction n using pair_induction with
  | h0 => simp
  | h1 => simpa using ⟨e, he⟩
  | h n h h' =>
    obtain ⟨f, hf⟩ := h
    obtain ⟨g, hg⟩ := h'
    refine ⟨2 * a * g + 2 * e * X b (n + 1) - f, ?_⟩
    rw [(two a n).1, (two b n).1]
    linear_combination 2 * a * hg + 2 * X b (n + 1) * he - hf

lemma pow_mod (k : ℤ) (n : ℕ) : 2 * a * k - k ^ 2 - 1 ∣ X a n - (a - k) * Y a n - k ^ n := by
  induction n using pair_induction with
  | h0 => simp
  | h1 => simp
  | h n h h' =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨d, hd⟩ := h'
    refine ⟨2 * a * d - c + k ^ n, ?_⟩
    rw [(two a n).1, (two a n).2]
    linear_combination 2 * a * hd - hc
end

section
variable {a : ℤ} (ha : 2 ≤ a)
include ha

lemma pos (n : ℕ) : 0 < X a n ∧ 0 ≤ Y a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [X_succ, Y_succ]
    have : 0 ≤ (a ^ 2 - 1) * Y a n := mul_nonneg (by nlinarith) ih.2
    constructor <;> nlinarith [ih.1, ih.2]

lemma Y_lt (n : ℕ) : Y a n < Y a (n + 1) := by
  rw [Y_succ]; nlinarith [pos ha n]
lemma Y_mono : StrictMono (Y a) := strictMono_nat_of_lt_succ (Y_lt ha)
lemma Y_ge (n : ℕ) : (n : ℤ) ≤ Y a n := by
  induction n with
  | zero => simp
  | succ n ih => have := Y_lt ha n; push_cast; omega
lemma X_ge (n : ℕ) : a * X a n ≤ X a (n + 1) := by
  rw [X_succ]
  have : 0 ≤ (a ^ 2 - 1) * Y a n := mul_nonneg (by nlinarith) (pos ha n).2
  omega
lemma X_mono : StrictMono (X a) := strictMono_nat_of_lt_succ fun n => by
  nlinarith [X_ge ha n, pos ha n]
lemma X_pow (n : ℕ) : a ^ n ≤ X a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by omega)).trans (X_ge ha n)

/-- nt.approx.pell-all. All solutions in natural numbers belong to the sequence: go back to the
solution `(ax - dy, ay - x)`. -/
lemma all_solutions (y : ℕ) : ∀ x : ℤ, 0 ≤ x → x ^ 2 - (a ^ 2 - 1) * (y : ℤ) ^ 2 = 1 →
    ∃ n, x = X a n ∧ (y : ℤ) = Y a n := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x hx h
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · refine ⟨0, ?_, by simp⟩
      simp only [CharP.cast_eq_zero] at h
      simp only [X_zero]; nlinarith
    have hy' : (1 : ℤ) ≤ y := by exact_mod_cast hy
    have h1 : 0 ≤ a * y - x := by
      by_contra hc
      nlinarith [mul_pos (show 0 < a * y by positivity) (show 0 < x by nlinarith)]
    have h2 : a * y - x < y := by
      by_contra hc
      have : x ≤ (a - 1) * y := by linarith
      have := mul_self_le_mul_self hx this
      nlinarith [mul_pos (show 0 < a - 1 by omega) (show (0 : ℤ) < y ^ 2 by positivity)]
    have h3 : 0 ≤ a * x - (a ^ 2 - 1) * y := by
      by_contra hc
      have hc : a * x < (a ^ 2 - 1) * y := by linarith
      have := mul_self_lt_mul_self (mul_nonneg (by omega) hx) hc
      have : a ^ 2 * (1 + (a ^ 2 - 1) * (y : ℤ) ^ 2) < (a ^ 2 - 1) ^ 2 * y ^ 2 := by
        have e : x ^ 2 = 1 + (a ^ 2 - 1) * (y : ℤ) ^ 2 := by linarith
        rw [← e]; nlinarith
      nlinarith [mul_nonneg (show 0 ≤ a ^ 2 - 1 by nlinarith) (sq_nonneg (y : ℤ))]
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le h1
    obtain ⟨n, hn, hn'⟩ := ih z (by omega) _ h3 (by rw [← hz]; linear_combination h)
    refine ⟨n + 1, ?_, ?_⟩
    · rw [X_succ, ← hn, ← hn', ← hz]; ring
    · rw [Y_succ, ← hn, ← hn', ← hz]; ring

/-! ### Step 2: divisibility -/

omit ha in
/-- `y_{nk} ≡ k x_n^{k-1} y_n` modulo `y_n³`, and `x_{nk} ≡ x_n^k` modulo `y_n²`. -/
lemma binomial (n k : ℕ) : Y a n ^ 2 ∣ X a (n * k) - X a n ^ k ∧ Y a n ∣ Y a (n * k) ∧
    Y a n ^ 3 ∣ Y a (n * (k + 1)) - (k + 1) * X a n ^ k * Y a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨c, hc⟩, ⟨e, he⟩, ⟨f, hf⟩⟩ := ih
    have e1 := add a (n * k) n
    have e2 := add a (n * (k + 1)) n
    have h1 : Y a n ^ 2 ∣ X a (n * (k + 1)) - X a n ^ (k + 1) := by
      refine ⟨c * X a n + (a ^ 2 - 1) * e, ?_⟩
      rw [mul_add, mul_one, e1.1]
      linear_combination X a n * hc + (a ^ 2 - 1) * Y a n * he
    refine ⟨h1, ⟨X a n ^ k * (k + 1) + Y a n ^ 2 * f, by linear_combination hf⟩, ?_⟩
    obtain ⟨g, hg⟩ := h1
    refine ⟨g + X a n * f, ?_⟩
    rw [mul_add n (k + 1), mul_one, e2.2]; push_cast
    linear_combination Y a n * hg + X a n * hf

lemma index_dvd (n m : ℕ) (hn : 1 ≤ n) (h : Y a n ∣ Y a m) : n ∣ m := by
  have e := (add a (n * (m / n)) (m % n)).2
  rw [Nat.div_add_mod] at e
  have h1 := (binomial (a := a) n (m / n)).2.1
  have h2 : Y a n ∣ X a (n * (m / n)) * Y a (m % n) :=
    (dvd_add_left (h1.mul_left _)).mp (e ▸ h)
  have h3 : IsCoprime (Y a n) (X a (n * (m / n))) :=
    ((coprime a (n * (m / n))).symm).of_isCoprime_of_dvd_left h1
  have h4 := h3.dvd_of_dvd_mul_left h2
  have h5 := Y_mono ha (Nat.mod_lt m hn)
  have h6 : Y a (m % n) = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (pos ha _).2 h5 h4
  have := Y_ge ha (m % n)
  exact Nat.dvd_of_mod_eq_zero (by omega)

lemma square_dvd (n m : ℕ) (hn : 1 ≤ n) (h : Y a n ^ 2 ∣ Y a m) : Y a n ∣ m := by
  obtain ⟨k, rfl⟩ := index_dvd ha n m hn ((dvd_pow_self _ (by norm_num)).trans h)
  cases k with
  | zero => simp
  | succ k =>
    have hy : Y a n ≠ 0 := by have := Y_ge ha n; omega
    have h1 : Y a n ^ 2 ∣ (k + 1) * X a n ^ k * Y a n :=
      (dvd_sub_right h).mp ((pow_dvd_pow _ (by norm_num)).trans (binomial (a := a) n k).2.2)
    rw [pow_two] at h1
    have h2 := Int.dvd_of_mul_dvd_mul_right hy h1
    have := (coprime a n).symm.pow_right (n := k) |>.dvd_of_dvd_mul_right h2
    push_cast
    exact this.mul_left _

omit ha in
lemma square_dvd_self (n k : ℕ) (hk : (k : ℤ) = Y a n) : Y a n ^ 2 ∣ Y a (n * k) := by
  cases k with
  | zero => simp
  | succ k =>
    push_cast at hk
    have h : Y a n ^ 2 ∣ (k + 1) * X a n ^ k * Y a n := ⟨X a n ^ k, by rw [hk]; ring⟩
    exact (dvd_sub_left h).mp ((pow_dvd_pow _ (by norm_num)).trans (binomial (a := a) n k).2.2)

/-! ### Step 3: equal remainders -/

omit ha in
lemma turn (n m : ℕ) : X a n ∣ X a (m + 2 * n) + X a m := by
  refine ⟨X a (m + n) + (a ^ 2 - 1) * Y a n * Y a m + X a m * X a n, ?_⟩
  rw [show m + 2 * n = m + n + n by ring, (add a (m + n) n).1, (add a m n).2]
  linear_combination (-X a m) * pell a n

omit ha in
lemma turn_back (n m : ℕ) (h : m ≤ 2 * n) : X a n ∣ X a (2 * n - m) + X a m := by
  refine ⟨2 * X a n * X a m - (a ^ 2 - 1) * 2 * Y a n * Y a m, ?_⟩
  rw [(sub a (2 * n) m h).1, Y_double, two_mul, (add a n n).1]
  linear_combination (-X a m) * pell a n

omit ha in
lemma period (n m q : ℕ) : X a n ∣ X a (m + 4 * n * q) - X a m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 := turn (a := a) n (m + 4 * n * q)
    have h2 := turn (a := a) n (m + 4 * n * q + 2 * n)
    rw [show m + 4 * n * q + 2 * n + 2 * n = m + 4 * n * (q + 1) by ring] at h2
    have := (h2.sub h1).add ih
    convert this using 1; ring

/-- Below `n` the numbers are smaller than half of `x_n`, or `n = 1`. -/
lemma half (n m : ℕ) (h : m < n) : 2 * X a m ≤ X a n ∧ (2 ≤ n → 2 * X a m < X a n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt (show 0 < n by omega)
  rw [zero_add] at h ⊢
  have h1 : X a m ≤ X a n := (X_mono ha).monotone (by omega)
  have h2 := pos ha n
  rw [X_succ]
  have h3 : 0 ≤ (a ^ 2 - 1) * Y a n := mul_nonneg (by nlinarith) h2.2
  refine ⟨by nlinarith, fun hn => ?_⟩
  have h4 : 0 < Y a n := by have := Y_ge ha n; omega
  have : 0 < (a ^ 2 - 1) * Y a n := mul_pos (by nlinarith) h4
  nlinarith

lemma remainders_lt (n i j : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (hj : j ≤ 2 * n)
    (h : X a n ∣ X a j - X a i) : j = i := by
  have small : ∀ m < n, ¬ X a n ∣ X a m := fun m hm hd =>
    absurd (Int.le_of_dvd (pos ha m).1 hd) (not_le.mpr (X_mono ha hm))
  have far : n < j → X a n ∣ X a (2 * n - j) + X a j ∧ 2 * n - j < n := fun h =>
    ⟨turn_back n j hj, by omega⟩
  rcases hin.eq_or_lt with rfl | hin
  · have h' : X a i ∣ X a j := (dvd_sub_left dvd_rfl).mp h
    rcases lt_trichotomy j i with hji | hji | hji
    · exact absurd h' (small j hji)
    · exact hji
    · obtain ⟨f1, f2⟩ := far hji
      exact absurd ((dvd_add_left h').mp f1) (small _ f2)
  · have p1 := (pos ha i).1
    have b1 := (half ha n i hin).2 (by omega)
    rcases lt_trichotomy j n with hji | rfl | hji
    · have p2 := (pos ha j).1
      have b2 := (half ha n j hji).2 (by omega)
      have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
      exact (X_mono ha).injective (by omega)
    · exact absurd ((dvd_sub_right dvd_rfl).mp h) (small i hin)
    · obtain ⟨f1, f2⟩ := far hji
      have p2 := (pos ha (2 * n - j)).1
      have b2 := (half ha n _ f2).2 (by omega)
      have f3 := f1.sub h
      have := Int.le_of_dvd (by omega) f3
      omega

/-- `x_i ≡ x_j` modulo `x_n` implies `j ≡ ± i` modulo `4n`. -/
lemma remainders (n i j : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (h : X a n ∣ X a j - X a i) :
    (4 * n : ℤ) ∣ j - i ∨ (4 * n : ℤ) ∣ j + i := by
  have e := Nat.mod_add_div j (4 * n)
  have hr : j % (4 * n) < 4 * n := Nat.mod_lt _ (by omega)
  have h1 := period (a := a) n (j % (4 * n)) (j / (4 * n))
  rw [e] at h1
  have h2 : X a n ∣ X a (j % (4 * n)) - X a i := by
    have := h.sub h1; convert this using 1; ring
  have e' : (j : ℤ) = (j % (4 * n) : ℕ) + 4 * n * (j / (4 * n) : ℕ) := by exact_mod_cast e.symm
  generalize j % (4 * n) = r at *
  generalize j / (4 * n) = q at *
  by_cases hr2 : r ≤ 2 * n
  · obtain rfl := remainders_lt ha n i r hi hin hr2 h2
    exact .inl ⟨q, by rw [e']; ring⟩
  · have h3 := turn_back (a := a) n (4 * n - r) (by omega)
    have h4 := turn (a := a) n (2 * n - (4 * n - r))
    rw [show 2 * n - (4 * n - r) + 2 * n = r by omega] at h4
    have h5 : X a n ∣ X a (4 * n - r) - X a i := by
      have := (h3.sub h4).add h2; convert this using 1; ring
    have := remainders_lt ha n i (4 * n - r) hi hin (by omega) h5
    refine .inr ⟨q + 1, ?_⟩
    rw [e']
    have : (r : ℤ) + i = 4 * n := by omega
    linear_combination this
end

/-! ### Steps 4 and 5: conditions that determine the index -/

/-- The conditions of the fourth step. -/
def Cond (a n x y u v s t b : ℕ) : Prop := 2 ≤ b ∧ 1 ≤ v ∧
  ((x : ℤ) ^ 2 - ((a : ℤ) ^ 2 - 1) * (y : ℤ) ^ 2 = 1 ∧
    (u : ℤ) ^ 2 - ((a : ℤ) ^ 2 - 1) * (v : ℤ) ^ 2 = 1 ∧
    (s : ℤ) ^ 2 - ((b : ℤ) ^ 2 - 1) * (t : ℤ) ^ 2 = 1) ∧
  y ^ 2 ∣ v ∧ (b ≡ 1 [MOD 4 * y] ∧ b ≡ a [MOD u]) ∧ s ≡ x [MOD u] ∧ (t ≡ n [MOD 4 * y] ∧ n ≤ y)

lemma mod_dvd {p q m : ℕ} : p ≡ q [MOD m] ↔ (m : ℤ) ∣ (p : ℤ) - q :=
  ⟨fun h => (Nat.modEq_iff_dvd.mp h.symm), fun h => (Nat.modEq_iff_dvd.mpr h).symm⟩

theorem step4 {a n x y u v s t b : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) (h : Cond a n x y u v s t b) :
    (x : ℤ) = X a n ∧ (y : ℤ) = Y a n := by
  obtain ⟨hb, hv, ⟨h1, h1', h1''⟩, h2, ⟨h3, h3'⟩, h4, h5, h5'⟩ := h
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  obtain ⟨i, hx, hy⟩ := all_solutions ha' y x (by positivity) h1
  obtain ⟨m, hu, hv'⟩ := all_solutions ha' v u (by positivity) h1'
  obtain ⟨j, hs, ht⟩ := all_solutions hb' t s (by positivity) h1''
  rw [mod_dvd] at h3 h3' h4 h5
  have hi : 1 ≤ i := by
    by_contra h0
    obtain rfl : i = 0 := by omega
    simp only [Y_zero] at hy; omega
  have h2' : Y a i ^ 2 ∣ Y a m := by rw [← hy, ← hv']; exact_mod_cast h2
  have him : i ≤ m := by
    refine (Y_mono ha').le_iff_le.mp (Int.le_of_dvd (by omega) ?_)
    exact (dvd_pow_self _ (by norm_num)).trans h2'
  have hym : Y a i ∣ m := square_dvd ha' i m hi h2'
  have hj : X a m ∣ X a j - X a i := by
    have e := X_mod (b : ℤ) a u h3' j
    rw [hs, hx] at h4; rw [hu] at h4 e
    have := h4.sub e; convert this using 1; ring
  have h4y : (4 * y : ℤ) ∣ 4 * m := by rw [hy]; exact mul_dvd_mul_left 4 hym
  have ht' : (4 * y : ℤ) ∣ j - n := by
    have e := (by exact_mod_cast h3 : (4 * y : ℤ) ∣ b - 1).trans (Y_mod (b : ℤ) j)
    rw [← ht] at e
    have := (by exact_mod_cast h5 : (4 * y : ℤ) ∣ t - n).sub e
    convert this using 1; ring
  have hiy : (i : ℤ) ≤ y := by rw [hy]; exact Y_ge ha' i
  have hni : n = i := by
    rcases remainders ha' m i j hi him hj with h | h
    · have := (h4y.trans h).sub ht'
      have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; constructor <;> omega)
      omega
    · have := (h4y.trans h).sub ht'
      have := Int.le_of_dvd (by omega) this
      omega
  rw [hni]; exact ⟨hx, hy⟩

theorem step5 {a n x y : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) (hx : (x : ℤ) = X a n)
    (hy : (y : ℤ) = Y a n) : ∃ u v s t b, Cond a n x y u v s t b := by
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hny : n ≤ y := by have := Y_ge ha' n; omega
  let m := 2 * (n * y)
  have hm : 1 ≤ m := by have := Nat.mul_pos hn (show 0 < y by omega); omega
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (pos ha' m).1.le
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (pos ha' m).2
  have hv1 : 1 ≤ v := by have := Y_ge ha' m; omega
  have hyv : (y : ℤ) ^ 2 ∣ v := by
    rw [← hv, hy, Y_double]
    exact (square_dvd_self n y hy).mul_left _
  -- `u` and `4y` have no common prime divisor
  have cop : IsCoprime (u : ℤ) (4 * y) := by
    have e := coprime (a : ℤ) m
    rw [hu, hv] at e
    have h2 : (2 : ℤ) ∣ v := by rw [← hv, Y_double, mul_assoc]; exact dvd_mul_right _ _
    have c2 : IsCoprime (u : ℤ) 2 := e.symm.of_isCoprime_of_dvd_left h2 |>.symm
    have cy : IsCoprime (u : ℤ) y :=
      e.symm.of_isCoprime_of_dvd_left ((dvd_pow_self _ (by norm_num)).trans hyv) |>.symm
    have : (4 : ℤ) = 2 * 2 := by norm_num
    rw [this]; exact (c2.mul_right c2).mul_right cy
  -- the Chinese remainder theorem
  obtain ⟨b, hb, hb1, hb2⟩ : ∃ b : ℕ, 2 ≤ b ∧ (4 * y : ℤ) ∣ b - 1 ∧ (u : ℤ) ∣ b - a := by
    obtain ⟨p, q, hpq⟩ := cop
    let b0 : ℤ := 1 + (a - 1) * (q * (4 * y))
    have hu1 : 1 ≤ (u : ℤ) := by have := (pos ha' m).1; omega
    have hy1 : 1 ≤ (y : ℤ) := by omega
    have hz : 1 ≤ 4 * (y : ℤ) * u := by nlinarith
    have hb0 : 2 ≤ b0 + 4 * y * u * (|b0| + 2) := by
      have := neg_abs_le b0
      nlinarith [abs_nonneg b0]
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b0 + 4 * y * u * (|b0| + 2) by omega)
    refine ⟨b, by omega, ⟨(a - 1) * q + u * (|b0| + 2), ?_⟩, ⟨-(a - 1) * p + 4 * y * (|b0| + 2), ?_⟩⟩
    · rw [← hb]; simp only [b0]; ring
    · rw [← hb]; simp only [b0]; linear_combination (a - 1 : ℤ) * hpq
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (pos hb' n).1.le
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (pos hb' n).2
  refine ⟨u, v, s, t, b, hb, hv1, ⟨?_, ?_, ?_⟩, by exact_mod_cast hyv, ⟨?_, ?_⟩, ?_, ?_, hny⟩
  · rw [hx, hy]; exact pell _ _
  · have := pell (a : ℤ) m; rwa [hu, hv] at this
  · have := pell (b : ℤ) n; rwa [hs, ht] at this
  · rw [mod_dvd]; exact_mod_cast hb1
  · rw [mod_dvd]; exact hb2
  · rw [mod_dvd, hx]
    have : (s : ℤ) = X b n := hs.symm
    rw [this]; exact X_mod _ _ _ hb2 n
  · rw [mod_dvd]
    have : (t : ℤ) = Y b n := ht.symm
    rw [this]; exact hb1.trans (Y_mod _ n)

/-- `x = x_n(a)` and `y = y_n(a)`, with `a ≥ 2`. -/
def Rel (x y a n : ℕ) : Prop := 2 ≤ a ∧ (x : ℤ) = X a n ∧ (y : ℤ) = Y a n

lemma rel_iff (x y a n : ℕ) : Rel x y a n ↔ 2 ≤ a ∧ ((n = 0 ∧ x = 1 ∧ y = 0) ∨
    (1 ≤ n ∧ ∃ w : Fin 5 → ℕ, Cond a n x y (w 0) (w 1) (w 2) (w 3) (w 4))) := by
  refine and_congr_right fun ha => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [X_zero, Y_zero, true_and, nonpos_iff_eq_zero, one_ne_zero, false_and, or_false]
    norm_cast
  · constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨u, v, s, t, b, h⟩ := step5 ha hn hx hy
      exact .inr ⟨hn, ![u, v, s, t, b], h⟩
    · rintro (⟨h, -⟩ | ⟨-, w, h⟩)
      · omega
      · exact step4 ha hn h

open Dioph Sum
open scoped Dioph Vector3

section
variable {α : Type} {f g h k : (α → ℕ) → ℕ}

lemma pell_dioph (hf : DiophFn f) (hg : DiophFn g) (hh : DiophFn h) :
    Dioph {v | (f v : ℤ) ^ 2 - ((h v : ℤ) ^ 2 - 1) * (g v : ℤ) ^ 2 = 1} := by
  refine Dioph.ext (((hf D* hf) D+ (hg D* hg)) D= (((hh D* hh) D* (hg D* hg)) D+ D.1)) fun v => ?_
  simp only [Set.mem_ofPred_eq, Function.const]
  zify
  constructor <;> intro h <;> linear_combination h

/-- The relation `x = x_n(a)`, `y = y_n(a)` is Diophantine, for Diophantine functions in place of
the variables. -/
theorem rel_dioph (hf : DiophFn f) (hg : DiophFn g) (hh : DiophFn h) (hk : DiophFn k) :
    Dioph {v | Rel (f v) (g v) (h v) (k v)} := by
  have F := reindex_diophFn (β := α ⊕ Fin 5) inl hf
  have G := reindex_diophFn (β := α ⊕ Fin 5) inl hg
  have H := reindex_diophFn (β := α ⊕ Fin 5) inl hh
  have K := reindex_diophFn (β := α ⊕ Fin 5) inl hk
  have w (i : Fin 5) : DiophFn fun v : α ⊕ Fin 5 → ℕ => v (inr i) := proj_dioph (inr i)
  have four := (D.4) D* G
  have cond := ((D.2) D≤ w 4) D∧ ((D.1) D≤ w 1) D∧
    (pell_dioph F G H D∧ pell_dioph (w 0) (w 1) H D∧ pell_dioph (w 2) (w 3) (w 4)) D∧
    (dvd_dioph (G D* G) (w 1)) D∧
    (modEq_dioph (w 4) (D.1) four D∧ modEq_dioph (w 4) H (w 0)) D∧
    modEq_dioph (w 2) F (w 0) D∧ modEq_dioph (w 3) K four D∧ (K D≤ G)
  refine Dioph.ext (((D.2) D≤ hh) D∧ (((hk D= D.0) D∧ (hf D= D.1) D∧ (hg D= D.0)) D∨
    (((D.1) D≤ hk) D∧ ex_dioph cond))) fun v => ?_
  simp only [Set.mem_ofPred_eq, rel_iff, Cond, pow_two (g v)]
  rfl

/-! ### Step 6: powers -/

lemma pow_iff (x y z : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) : z = x ^ y ↔ ∃ w : Fin 4 → ℕ,
    Rel (w 0) (w 3) (x + 2) (y + 1) ∧ Rel (w 1) (w 2) (w 0) y ∧
    ∃ M : ℤ, M = 2 * w 0 * x - x ^ 2 - 1 ∧ M ∣ z - (w 1 - w 2 * (w 0 - x)) ∧ (z : ℤ) < M := by
  have hx2 : (2 : ℤ) ≤ (x + 2 : ℕ) := by omega
  -- `M > x^y`
  have big : ∀ a : ℕ, (a : ℤ) = X (x + 2 : ℕ) (y + 1) → 2 ≤ a ∧
      (x : ℤ) ^ y < 2 * a * x - x ^ 2 - 1 := by
    intro a ha
    have h1 := X_pow hx2 (y + 1)
    rw [← ha] at h1
    have h2 : ((x : ℤ) + 2) ^ 1 ≤ (x + 2) ^ (y + 1) := pow_le_pow_right₀ (by omega) (by omega)
    have h3 : (x : ℤ) ^ y < (x + 2) ^ (y + 1) := by
      calc (x : ℤ) ^ y ≤ (x + 2) ^ y := pow_le_pow_left₀ (by omega) (by omega) _
        _ < _ := pow_lt_pow_right₀ (by omega) (by omega)
    push_cast at h1
    have h4 : (x : ℤ) + 2 ≤ a := by linarith [pow_one ((x : ℤ) + 2)]
    have hx' : (1 : ℤ) ≤ x := by exact_mod_cast hx
    refine ⟨by omega, ?_⟩
    nlinarith
  constructor
  · rintro rfl
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (pos hx2 (y + 1)).1.le
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (pos hx2 (y + 1)).2
    obtain ⟨ha2, hM⟩ := big a ha.symm
    have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha2
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (pos ha' y).1.le
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (pos ha' y).2
    refine ⟨![a, p, q, c], ⟨by omega, ha.symm, hc.symm⟩, ⟨ha2, hp.symm, hq.symm⟩, _, rfl, ?_, ?_⟩
    · have := (pow_mod (a : ℤ) x y).neg_right
      rw [hp, hq] at this
      change _ ∣ ((x ^ y : ℕ) : ℤ) - ((p : ℤ) - q * (a - x))
      change 2 * (a : ℤ) * x - x ^ 2 - 1 ∣ _
      convert this using 1
      push_cast
      change _ = -((p : ℤ) - (a - x) * q - x ^ y)
      ring
    · push_cast; exact hM
  · rintro ⟨w, ⟨-, ha, -⟩, ⟨ha2, hp, hq⟩, M, rfl, h1, h2⟩
    obtain ⟨-, hM⟩ := big _ ha
    have := h1.add (pow_mod (w 0 : ℤ) x y)
    rw [← hp, ← hq] at this
    have e : (z : ℤ) - (w 1 - w 2 * (w 0 - x)) + (w 1 - (w 0 - x) * w 2 - x ^ y) = z - x ^ y := by
      ring
    rw [e] at this
    have p : (0 : ℤ) ≤ x ^ y := by positivity
    have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; constructor <;> omega)
    have : (z : ℤ) = x ^ y := by omega
    exact_mod_cast this

/-- Powers of Diophantine functions are Diophantine. -/
theorem pow_dioph (hf : DiophFn f) (hg : DiophFn g) : DiophFn fun v => f v ^ g v := by
  have F := reindex_diophFn (β := Option α) some hf
  have G := reindex_diophFn (β := Option α) some hg
  have Z : DiophFn fun v : Option α → ℕ => v none := proj_dioph none
  have F' := reindex_diophFn (β := Option α ⊕ Fin 4) inl F
  have G' := reindex_diophFn (β := Option α ⊕ Fin 4) inl G
  have Z' := reindex_diophFn (β := Option α ⊕ Fin 4) inl Z
  have w (i : Fin 4) : DiophFn fun v : Option α ⊕ Fin 4 → ℕ => v (inr i) := proj_dioph (inr i)
  -- the condition on `z`, without subtraction
  have hM : Dioph {v : Option α ⊕ Fin 4 → ℕ | ∃ M : ℤ,
      M = 2 * v (inr 0) * f ((v ∘ inl) ∘ some) - f ((v ∘ inl) ∘ some) ^ 2 - 1 ∧
      M ∣ v (inl none) - (v (inr 1) - v (inr 2) * (v (inr 0) - f ((v ∘ inl) ∘ some))) ∧
      (v (inl none) : ℤ) < M} := by
    have F2 := reindex_diophFn (β := (Option α ⊕ Fin 4) ⊕ Fin 1) inl F'
    have Z2 := reindex_diophFn (β := (Option α ⊕ Fin 4) ⊕ Fin 1) inl Z'
    have w2 (i : Fin 4) := reindex_diophFn (β := (Option α ⊕ Fin 4) ⊕ Fin 1) inl (w i)
    have m : DiophFn fun v : (Option α ⊕ Fin 4) ⊕ Fin 1 → ℕ => v (inr 0) := proj_dioph (inr 0)
    refine Dioph.ext (ex_dioph (((m D+ (F2 D* F2)) D+ D.1 D= ((D.2) D* w2 0) D* F2) D∧
      (modEq_dioph (Z2 D+ (w2 2 D* w2 0)) (w2 1 D+ (w2 2 D* F2)) m) D∧ (Z2 D< m))) fun v => ?_
    constructor
    · rintro ⟨m, h1, h2, h3⟩
      replace h2 := mod_dvd.mp h2
      change m 0 + f ((v ∘ inl) ∘ some) * f ((v ∘ inl) ∘ some) + 1 =
        2 * v (inr 0) * f ((v ∘ inl) ∘ some) at h1
      change (m 0 : ℤ) ∣ ((v (inl none) + v (inr 2) * v (inr 0) : ℕ) : ℤ) -
        ((v (inr 1) + v (inr 2) * f ((v ∘ inl) ∘ some) : ℕ) : ℤ) at h2
      change v (inl none) < m 0 at h3
      refine ⟨m 0, ?_, ?_, by exact_mod_cast h3⟩
      · zify at h1; linear_combination h1
      · convert h2 using 1; push_cast; ring
    · rintro ⟨M, h1, h2, h3⟩
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ M by omega)
      refine ⟨fun _ => m, ?_, mod_dvd.mpr ?_, ?_⟩
      · change m + f ((v ∘ inl) ∘ some) * f ((v ∘ inl) ∘ some) + 1 =
          2 * v (inr 0) * f ((v ∘ inl) ∘ some)
        zify; linear_combination h1
      · change (m : ℤ) ∣ ((v (inl none) + v (inr 2) * v (inr 0) : ℕ) : ℤ) -
          ((v (inr 1) + v (inr 2) * f ((v ∘ inl) ∘ some) : ℕ) : ℤ)
        convert h2 using 1; push_cast; ring
      · change v (inl none) < m
        exact_mod_cast h3
  have main := ex_dioph ((rel_dioph (w 0) (w 3) (F' D+ D.2) (G' D+ D.1)) D∧
    (rel_dioph (w 1) (w 2) (w 0) G') D∧ hM)
  refine Dioph.ext (((G D= D.0) D∧ (Z D= D.1)) D∨ (((F D= D.0) D∧ (D.1 D≤ G)) D∧ (Z D= D.0)) D∨
    (((D.1) D≤ F) D∧ ((D.1) D≤ G) D∧ main)) fun v => ?_
  change (g (v ∘ some) = 0 ∧ v none = 1 ∨ (f (v ∘ some) = 0 ∧ 1 ≤ g (v ∘ some)) ∧ v none = 0 ∨
    1 ≤ f (v ∘ some) ∧ 1 ≤ g (v ∘ some) ∧ _) ↔ f (v ∘ some) ^ g (v ∘ some) = v none
  rcases Nat.eq_zero_or_pos (g (v ∘ some)) with h0 | h0
  · simp [h0, eq_comm]
  rcases Nat.eq_zero_or_pos (f (v ∘ some)) with h1 | h1
  · simp [h1, h0.ne', eq_comm]; omega
  have e := pow_iff _ _ (v none) h1 h0
  rw [eq_comm (b := v none), e]
  simp only [h0.ne', h1.ne', false_and, false_or]
  exact ⟨fun h => h.2.2, fun h => ⟨h1, h0, h⟩⟩
end

/-- logic.diagonal.exponential-diophantine.proof. The relation `z = x^y` is Diophantine, and so
are `x = x_n(a)` and `y = y_n(a)` for `a ≥ 2`, where the numbers are given by the powers of
`a + √(a² - 1)`. -/
theorem cert : Dioph {v : Fin 3 → ℕ | v 2 = v 0 ^ v 1} ∧
    Dioph {v : Fin 3 → ℕ | 2 ≤ v 1 ∧ (v 0 : ℤ) = X (v 1) (v 2)} ∧
    Dioph {v : Fin 3 → ℕ | 2 ≤ v 1 ∧ (v 0 : ℤ) = Y (v 1) (v 2)} ∧
    ∀ a : ℤ, 2 ≤ a → ∀ n, 0 ≤ X a n ∧ 0 ≤ Y a n ∧
      (X a n : ℝ) + Y a n * √((a : ℝ) ^ 2 - 1) = ((a : ℝ) + √((a : ℝ) ^ 2 - 1)) ^ n := by
  have p (i : Fin 3) : DiophFn fun v : Fin 3 ⊕ Fin 1 → ℕ => v (inl i) := proj_dioph _
  have o : DiophFn fun v : Fin 3 ⊕ Fin 1 → ℕ => v (inr 0) := proj_dioph _
  refine ⟨eq_dioph (proj_dioph 2) (pow_dioph (proj_dioph 0) (proj_dioph 1)), ?_, ?_,
    fun a ha n => ⟨(pos ha n).1.le, (pos ha n).2, powers a ha n⟩⟩
  · refine Dioph.ext (ex_dioph (rel_dioph (p 0) o (p 1) (p 2))) fun v => ?_
    constructor
    · rintro ⟨w, h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le
        (pos (a := v 1) (by exact_mod_cast h1) (v 2)).2
      exact ⟨fun _ => y, h1, h2, hy.symm⟩
  · refine Dioph.ext (ex_dioph (rel_dioph o (p 0) (p 1) (p 2))) fun v => ?_
    constructor
    · rintro ⟨w, h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le
        (pos (a := v 1) (by exact_mod_cast h1) (v 2)).1.le
      exact ⟨fun _ => y, h1, hy.symm, h2⟩

end Arche.Lessons.MachinesAndEquations.Pell

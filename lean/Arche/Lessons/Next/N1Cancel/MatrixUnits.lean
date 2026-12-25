import Arche.Lessons.Next.N1Cancel.OneSided

/-!
# Matrix units made from one defect

The solution of `x.ring.cancel.matrix-units`.
-/

namespace Arche.Lessons.Next.N1Cancel.MatrixUnits

open OneSided Finset

variable {R : Type*} [Ring R] {a b : R}

/-- `e_ij = b ^ i e a ^ j` with `e = 1 - b a`. -/
def unit (a b : R) (i j : ℕ) : R := b ^ i * (1 - b * a) * a ^ j

/-- `f_n = 1 - b ^ n a ^ n`. -/
def f (a b : R) (n : ℕ) : R := 1 - b ^ n * a ^ n

/-- The right ideal `x R`, as a submodule for the action of `R` on itself from the right. -/
def rightIdeal (x : R) : Submodule Rᵐᵒᵖ R where
  carrier := {y | ∃ r, y = x * r}
  add_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, (mul_add x r s).symm⟩
  zero_mem' := ⟨0, (mul_zero x).symm⟩
  smul_mem' := by
    rintro c _ ⟨r, rfl⟩
    exact ⟨r * c.unop, by rw [MulOpposite.smul_eq_mul_unop, mul_assoc]⟩

/-- Step 1, the bracket in the middle: `e a ^ j b ^ k e` is `e` if `j = k` and `0` otherwise. -/
theorem middle (hab : a * b = 1) (j k : ℕ) :
    (1 - b * a) * (a ^ j * b ^ k) * (1 - b * a) = if j = k then 1 - b * a else 0 := by
  rcases lt_trichotomy j k with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m, k = j + (m + 1) := ⟨k - j - 1, by omega⟩
    rw [ite_eq_right (by omega), pow_mul_pow_add hab, pow_succ', ← mul_assoc (1 - b * a),
      defect_mul hab, zero_mul, zero_mul]
  · rw [ite_eq_left rfl, pow_mul_pow_eq_one j hab, mul_one, defect_idem hab]
  · obtain ⟨m, rfl⟩ : ∃ m, j = (m + 1) + k := ⟨j - k - 1, by omega⟩
    rw [ite_eq_right (by omega), pow_add_mul_pow hab, mul_assoc, pow_succ, mul_assoc (a ^ m),
      mul_defect hab, mul_zero, mul_zero]

/-- Step 1. The rule of multiplication. -/
theorem unit_mul_unit (hab : a * b = 1) (i j k l : ℕ) :
    unit a b i j * unit a b k l = if j = k then unit a b i l else 0 := by
  have h : unit a b i j * unit a b k l =
      b ^ i * ((1 - b * a) * (a ^ j * b ^ k) * (1 - b * a)) * a ^ l := by
    simp only [unit, mul_assoc]
  rw [h, middle hab]
  split_ifs
  · rfl
  · rw [mul_zero, zero_mul]

/-- Step 1. No `e_ij` is zero, since `a ^ i e_ij b ^ j = e`. -/
theorem unit_ne_zero (hab : a * b = 1) (hba : b * a ≠ 1) (i j : ℕ) : unit a b i j ≠ 0 := by
  intro h
  have h1 : a ^ i * unit a b i j * b ^ j = 1 - b * a := by
    calc a ^ i * unit a b i j * b ^ j = (a ^ i * b ^ i) * (1 - b * a) * (a ^ j * b ^ j) := by
          simp only [unit, mul_assoc]
      _ = 1 - b * a := by
          rw [pow_mul_pow_eq_one i hab, pow_mul_pow_eq_one j hab, one_mul, mul_one]
  rw [h, mul_zero, zero_mul] at h1
  exact defect_ne_zero hba h1.symm

/-- Step 2. `e_ii = b ^ i a ^ i - b ^ (i + 1) a ^ (i + 1)`. -/
theorem unit_diag (a b : R) (i : ℕ) :
    unit a b i i = b ^ i * a ^ i - b ^ (i + 1) * a ^ (i + 1) := by
  rw [unit, mul_sub, mul_one, sub_mul, pow_succ b, pow_succ' a]
  simp only [mul_assoc]

/-- Step 2. The sum telescopes. -/
theorem f_eq_sum (a b : R) (n : ℕ) : f a b n = ∑ i ∈ range n, unit a b i i := by
  rw [sum_congr rfl fun i _ => unit_diag a b i, sum_range_sub' (fun i => b ^ i * a ^ i) n,
    pow_zero, pow_zero, mul_one, f]

/-- The sum of the first `n` diagonal units times `e_kk`. -/
theorem f_mul_unit (hab : a * b = 1) (n k : ℕ) :
    f a b n * unit a b k k = if k < n then unit a b k k else 0 := by
  rw [f_eq_sum, sum_mul, sum_congr rfl fun i _ => unit_mul_unit hab i i k k]
  by_cases h : k < n
  · rw [ite_eq_left h, sum_eq_single_of_mem k (mem_range.mpr h) fun i _ hi => ite_eq_right hi, ite_eq_left rfl]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun i hi => ite_eq_right ?_
    have := mem_range.mp hi
    omega

/-- Steps 2 and 3. `f_m f_n = f_n` for `n ≤ m`. -/
theorem f_mul_f (hab : a * b = 1) {m n : ℕ} (h : n ≤ m) : f a b m * f a b n = f a b n := by
  conv_lhs => rw [f_eq_sum a b n, mul_sum]
  rw [f_eq_sum a b n]
  refine sum_congr rfl fun k hk => ?_
  rw [f_mul_unit hab, ite_eq_left (lt_of_lt_of_le (mem_range.mp hk) h)]

/-- Step 3. `f_n R` lies in `f_(n+1) R` and is different from it. -/
theorem rightIdeal_lt (hab : a * b = 1) (hba : b * a ≠ 1) (n : ℕ) :
    rightIdeal (f a b n) < rightIdeal (f a b (n + 1)) := by
  refine lt_of_le_of_ne ?_ fun heq => ?_
  · rintro _ ⟨r, rfl⟩
    exact ⟨f a b n * r, by rw [← mul_assoc, f_mul_f hab (Nat.le_succ n)]⟩
  · have hmem : unit a b n n ∈ rightIdeal (f a b (n + 1)) :=
      ⟨unit a b n n, by rw [f_mul_unit hab, ite_eq_left (Nat.lt_succ_self n)]⟩
    rw [← heq] at hmem
    obtain ⟨r, hr⟩ := hmem
    have h1 : f a b n * unit a b n n = unit a b n n := by
      rw [hr, ← mul_assoc, f_mul_f hab le_rfl]
    rw [f_mul_unit hab, ite_eq_right (lt_irrefl n)] at h1
    exact unit_ne_zero hab hba n n h1.symm

/-- **x.ring.cancel.matrix-units.solution.** Let `a b = 1`, `b a ≠ 1`, `e = 1 - b a`,
`e_ij = b ^ i e a ^ j` and `f_n = 1 - b ^ n a ^ n`. (a) The `e_ij` multiply like matrix units and
none is zero. (b) `f_n = e_00 + ... + e_(n-1)(n-1)`, and `f_n² = f_n`. (c) The right ideals
`f_n R` increase strictly. So in a ring in which every increasing chain of right ideals stops,
`a b = 1` implies `b a = 1`. -/
theorem matrixUnits (R : Type*) [Ring R] :
    (∀ a b : R, a * b = 1 → b * a ≠ 1 →
      (∀ i j, unit a b i j = b ^ i * (1 - b * a) * a ^ j) ∧
      (∀ i j k l, unit a b i j * unit a b k l = if j = k then unit a b i l else 0) ∧
      (∀ i j, unit a b i j ≠ 0) ∧
      (∀ n, 1 - b ^ n * a ^ n = ∑ i ∈ range n, unit a b i i) ∧
      (∀ n, (1 - b ^ n * a ^ n) ^ 2 = 1 - b ^ n * a ^ n) ∧
      (∀ n, (rightIdeal (1 - b ^ n * a ^ n) : Set R) = {y | ∃ r, y = (1 - b ^ n * a ^ n) * r}) ∧
      StrictMono fun n => rightIdeal (1 - b ^ n * a ^ n)) ∧
    ((∀ I : ℕ → Submodule Rᵐᵒᵖ R, (∀ n, I n ≤ I (n + 1)) → ∃ n, ∀ m, n ≤ m → I m = I n) →
      ∀ a b : R, a * b = 1 → b * a = 1) := by
  refine ⟨fun a b hab hba => ⟨fun _ _ => rfl, unit_mul_unit hab, unit_ne_zero hab hba,
    f_eq_sum a b, fun n => ?_, fun _ => rfl, strictMono_nat_of_lt_succ (rightIdeal_lt hab hba)⟩,
    fun hchain a b hab => ?_⟩
  · rw [pow_two]
    exact f_mul_f hab le_rfl
  · by_contra hba
    obtain ⟨n, hn⟩ := hchain (fun n => rightIdeal (f a b n)) fun n => (rightIdeal_lt hab hba n).le
    exact (rightIdeal_lt hab hba n).ne (hn (n + 1) (Nat.le_succ n)).symm

end Arche.Lessons.Next.N1Cancel.MatrixUnits

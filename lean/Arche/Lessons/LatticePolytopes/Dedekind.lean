import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Dedekind sums: the lattice points of a rectangle below its diagonal, counted by columns
and by rows. -/

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Dedekind
open Finset

/-- The sawtooth function: 0 at the integers, and `x - ⌊x⌋ - 1/2` elsewhere. -/
def saw (x : ℝ) : ℝ := open Classical in
  if ∃ m : ℤ, (m : ℝ) = x then 0 else x - ⌊x⌋ - 1 / 2

/-- The Dedekind sum. -/
def s (h k : ℕ) : ℝ := ∑ i ∈ Ico 1 k, saw ((i : ℝ) / k) * saw ((h * i : ℝ) / k)

/-- The sum of `i ⌊hi/k⌋`; for natural numbers `h * i / k` is the integer part. -/
def A (h k : ℕ) : ℝ := ∑ i ∈ Ico 1 k, (i : ℝ) * (h * i / k : ℕ)

lemma floor_eq (a k : ℕ) : ⌊(a : ℝ) / k⌋ = ((a / k : ℕ) : ℤ) := by
  have := Nat.floor_div_eq_div (K := ℝ) a k
  rw [← this, Int.natCast_floor_eq_floor (by positivity)]

lemma quot_rem (a k : ℕ) (hk : 0 < k) :
    (a : ℝ) / k - ((a / k : ℕ) : ℝ) = ((a % k : ℕ) : ℝ) / k := by
  have e : (a : ℝ) = k * (a / k : ℕ) + (a % k : ℕ) := by exact_mod_cast (Nat.div_add_mod a k).symm
  have : (k : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

/-- The value of the sawtooth function at a fraction that is not an integer. -/
lemma saw_frac (a k : ℕ) (hk : 0 < k) (nd : ¬ k ∣ a) :
    saw ((a : ℝ) / k) = (a : ℝ) / k - (a / k : ℕ) - 1 / 2 := by
  have k0 : (k : ℝ) ≠ 0 := by positivity
  rw [saw, ite_eq_right, floor_eq, Int.cast_natCast]
  rintro ⟨m, hm⟩
  rw [eq_div_iff k0] at hm
  have : (m * k : ℤ) = a := by exact_mod_cast hm
  exact nd (Int.natCast_dvd_natCast.mp ⟨m, by rw [← this, mul_comm]⟩)

/-! The multiples `h i` have different remainders `1, …, k-1`. -/

/-- With `a h + b k = 1`, `k` divides `h i` only if it divides `i`. -/
lemma dvd_of_mul (h k : ℕ) (co : Nat.Coprime h k) (i : ℤ) (d : (k : ℤ) ∣ h * i) : (k : ℤ) ∣ i := by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.mpr co
  have : i = a * (h * i) + b * k * i := by linear_combination -i * e
  rw [this]
  exact dvd_add (d.mul_left a) ⟨b * i, by ring⟩

lemma not_dvd (h k : ℕ) (co : Nat.Coprime h k) {i : ℕ} (hi : i ∈ Ico 1 k) : ¬ k ∣ h * i := by
  intro d
  have := Int.natCast_dvd_natCast.mp (dvd_of_mul h k co i (by exact_mod_cast d))
  rw [mem_Ico] at hi
  exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

lemma remainders (h k : ℕ) (co : Nat.Coprime h k) (f : ℕ → ℝ) :
    ∑ i ∈ Ico 1 k, f (h * i % k) = ∑ r ∈ Ico 1 k, f r := by
  have inj : Set.InjOn (fun i => h * i % k) (Ico 1 k : Finset ℕ) := by
    intro i hi j hj e
    simp only [coe_Ico, Set.mem_Ico] at hi hj
    have m : (k : ℤ) ∣ h * ((j : ℤ) - i) := by
      have := (Nat.modEq_iff_dvd (n := k) (a := h * i) (b := h * j)).mp e
      push_cast at this
      rwa [mul_sub]
    have := Int.eq_zero_of_abs_lt_dvd (dvd_of_mul h k co _ m) (by rw [abs_lt]; omega)
    omega
  have im : (Ico 1 k).image (fun i => h * i % k) = Ico 1 k := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
      have := not_dvd h k co hi
      rw [mem_Ico] at hi ⊢
      exact ⟨Nat.pos_of_ne_zero fun z => this (Nat.dvd_of_mod_eq_zero z),
        Nat.mod_lt _ (by omega)⟩
    · rw [card_image_of_injOn inj]
  conv_rhs => rw [← im, sum_image inj]

lemma sum_id (k : ℕ) (hk : 1 ≤ k) : ∑ i ∈ Ico 1 k, (i : ℝ) = k * (k - 1) / 2 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_succ_top hn, ih]; push_cast; ring

lemma sum_sq (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Ico 1 k, (i : ℝ) ^ 2 = (k - 1) * k * (2 * k - 1) / 6 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_succ_top hn, ih]; push_cast; ring

lemma sum_one (k : ℕ) (hk : 1 ≤ k) (c : ℝ) : ∑ _i ∈ Ico 1 k, c = (k - 1) * c := by
  simp [Nat.cast_sub hk]

/-- Step 1. The Dedekind sum in terms of integer parts. -/
lemma step1 (h k : ℕ) (hk : 1 ≤ k) (co : Nat.Coprime h k) :
    s h k = h * (k - 1) * (2 * k - 1) / (6 * k) - (k - 1) / 4 - A h k / k := by
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have val (i : ℕ) (hi : i ∈ Ico 1 k) : saw ((h * i : ℝ) / k)
      = (h * i : ℝ) / k - (h * i / k : ℕ) - 1 / 2 := by
    have := saw_frac (h * i) k hk (not_dvd h k co hi)
    push_cast at this ⊢; exact this
  have first (i : ℕ) (hi : i ∈ Ico 1 k) : saw ((i : ℝ) / k) = (i : ℝ) / k - 1 / 2 := by
    rw [mem_Ico] at hi
    rw [saw_frac i k hk (Nat.not_dvd_of_pos_of_lt hi.1 hi.2), Nat.div_eq_of_lt hi.2]
    simp
  -- the second factors have the sum zero
  have zero : ∑ i ∈ Ico 1 k, saw ((h * i : ℝ) / k) = 0 := by
    calc _ = ∑ i ∈ Ico 1 k, (((h * i % k : ℕ) : ℝ) / k - 1 / 2) := by
          refine sum_congr rfl fun i hi => ?_
          rw [val i hi, ← quot_rem _ _ hk]; push_cast; rfl
      _ = ∑ r ∈ Ico 1 k, ((r : ℝ) / k - 1 / 2) := remainders h k co fun r => (r : ℝ) / k - 1 / 2
      _ = 0 := by
          rw [sum_sub_distrib, ← sum_div, sum_id k hk, sum_one k hk]
          field_simp; ring
  have rep : s h k = ∑ i ∈ Ico 1 k,
      (i : ℝ) / k * ((h * i : ℝ) / k - (h * i / k : ℕ) - 1 / 2) := by
    have : s h k = ∑ i ∈ Ico 1 k, (i : ℝ) / k * saw ((h * i : ℝ) / k)
        - 1 / 2 * ∑ i ∈ Ico 1 k, saw ((h * i : ℝ) / k) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [first i hi]; ring
    rw [this, zero, mul_zero, sub_zero]
    exact sum_congr rfl fun i hi => by rw [val i hi]
  have split : s h k = h / k ^ 2 * ∑ i ∈ Ico 1 k, (i : ℝ) ^ 2 - A h k / k
      - 1 / (2 * k) * ∑ i ∈ Ico 1 k, (i : ℝ) := by
    rw [rep, A, mul_sum, mul_sum, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    field_simp
  rw [split, sum_sq k hk, sum_id k hk]
  field_simp; ring

/-- Step 2. The sum of the squares of the remainders, computed twice. -/
lemma step2 (h k : ℕ) (hk : 1 ≤ k) (co : Nat.Coprime h k) :
    2 * h / k * A h k = (h ^ 2 - 1) / k ^ 2 * ∑ i ∈ Ico 1 k, (i : ℝ) ^ 2
      + ∑ i ∈ Ico 1 k, ((h * i / k : ℕ) : ℝ) ^ 2 := by
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have one : ∑ i ∈ Ico 1 k, ((h * i : ℝ) / k - (h * i / k : ℕ)) ^ 2
      = 1 / k ^ 2 * ∑ i ∈ Ico 1 k, (i : ℝ) ^ 2 := by
    rw [mul_sum, ← remainders h k co fun r => 1 / (k : ℝ) ^ 2 * (r : ℝ) ^ 2]
    refine sum_congr rfl fun i _ => ?_
    have := quot_rem (h * i) k hk
    push_cast at this ⊢
    rw [this]; ring
  have two : ∑ i ∈ Ico 1 k, ((h * i : ℝ) / k - (h * i / k : ℕ)) ^ 2
      = h ^ 2 / k ^ 2 * ∑ i ∈ Ico 1 k, (i : ℝ) ^ 2 - 2 * h / k * A h k
        + ∑ i ∈ Ico 1 k, ((h * i / k : ℕ) : ℝ) ^ 2 := by
    rw [A, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [two] at one
  linear_combination -one

/-- The sum of the integer parts themselves. -/
lemma sum_floor (h k : ℕ) (hk : 1 ≤ k) (co : Nat.Coprime h k) :
    ∑ i ∈ Ico 1 k, ((h * i / k : ℕ) : ℝ) = (h - 1) * (k - 1) / 2 := by
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have e : ∑ i ∈ Ico 1 k, ((h * i / k : ℕ) : ℝ)
      = ∑ i ∈ Ico 1 k, (h * i : ℝ) / k - ∑ r ∈ Ico 1 k, (r : ℝ) / k := by
    rw [← remainders h k co fun r => (r : ℝ) / k, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := quot_rem (h * i) k hk
    push_cast at this ⊢
    linarith
  rw [e, ← sum_div, ← sum_div, ← mul_sum, sum_id k hk]
  field_simp

/-- A row of the rectangle: the number of points below the diagonal. -/
lemma row (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) (co : Nat.Coprime h k) {j : ℕ}
    (hj : j ∈ Ico 1 h) :
    ((((Ico 1 k).filter fun i => j ≤ h * i / k).card : ℕ) : ℝ) = k - 1 - (k * j / h : ℕ) := by
  have nd := not_dvd k h co.symm hj
  have eq : ((Ico 1 k).filter fun i => j ≤ h * i / k) = Ico (k * j / h + 1) k := by
    ext i
    rw [mem_filter, mem_Ico, mem_Ico, Nat.le_div_iff_mul_le hk, Nat.succ_le_iff (m := k * j / h),
      Nat.div_lt_iff_lt_mul hh]
    have ne : k * j ≠ h * i := fun e => nd ⟨i, e⟩
    rw [mem_Ico] at hj
    constructor
    · rintro ⟨⟨_, b⟩, c⟩
      exact ⟨by rw [mul_comm i h]; exact lt_of_le_of_ne (by rwa [mul_comm k j]) ne, b⟩
    · rintro ⟨a, b⟩
      refine ⟨⟨Nat.pos_of_ne_zero ?_, b⟩, by linarith⟩
      rintro rfl; simp at a
  have lt : k * j / h < k := by
    rw [Nat.div_lt_iff_lt_mul hh]
    exact Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hj).2 hk
  rw [eq, Nat.card_Ico, Nat.cast_sub lt]
  push_cast; ring

/-- Step 3. The weights `2j-1` of the points below the diagonal, added by columns and by rows. -/
lemma step3 (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) (co : Nat.Coprime h k) :
    ∑ i ∈ Ico 1 k, ((h * i / k : ℕ) : ℝ) ^ 2
      = (k - 1) * (h - 1) ^ 2 - 2 * A k h + (h - 1) * (k - 1) / 2 := by
  have odd (m : ℕ) : ((m : ℕ) : ℝ) ^ 2 = ∑ j ∈ Ico 1 (m + 1), (2 * (j : ℝ) - 1) := by
    induction m with
    | zero => simp
    | succ n ih => rw [sum_Ico_succ_top (by omega), ← ih]; push_cast; ring
  have column (i : ℕ) (hi : i ∈ Ico 1 k) : ((h * i / k : ℕ) : ℝ) ^ 2
      = ∑ j ∈ Ico 1 h, if j ≤ h * i / k then (2 * (j : ℝ) - 1) else 0 := by
    rw [odd, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    have : h * i / k < h := by
      rw [Nat.div_lt_iff_lt_mul hk]
      exact Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hi).2 hh
    ext j
    simp only [mem_Ico, mem_filter]
    omega
  rw [sum_congr rfl column, sum_comm]
  have rows : ∀ j ∈ Ico 1 h, (∑ i ∈ Ico 1 k, if j ≤ h * i / k then (2 * (j : ℝ) - 1) else 0)
      = (2 * (j : ℝ) - 1) * (k - 1 - (k * j / h : ℕ)) := by
    intro j hj
    rw [← sum_filter, sum_const, nsmul_eq_mul, row h k hh hk co hj, mul_comm]
  have expand : ∑ j ∈ Ico 1 h, (2 * (j : ℝ) - 1) * (k - 1 - (k * j / h : ℕ))
      = (k - 1) * (2 * ∑ j ∈ Ico 1 h, (j : ℝ) - ∑ _j ∈ Ico 1 h, (1 : ℝ)) - 2 * A k h
        + ∑ j ∈ Ico 1 h, ((k * j / h : ℕ) : ℝ) := by
    rw [A, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl rows, expand, sum_id h hh, sum_one h hh, sum_floor k h hh co.symm]
  ring

/-- `geo.lattice-polytopes.dedekind.proof`: the reciprocity law of the Dedekind sums. -/
theorem dedekind (h k : ℕ) (hh : 1 ≤ h) (hk : 1 ≤ k) (co : Nat.Coprime h k) :
    s h k + s k h = -(1 / 4) + 1 / 12 * ((h : ℝ) / k + k / h + 1 / (h * k)) := by
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have h0 : (h : ℝ) ≠ 0 := by positivity
  have both : A h k / k + A k h / h = 1 / (2 * h) * ((h ^ 2 - 1) / k ^ 2
      * ((k - 1) * k * (2 * k - 1) / 6) + (k - 1) * (h - 1) ^ 2 + (h - 1) * (k - 1) / 2) := by
    have e := step2 h k hk co
    rw [step3 h k hh hk co, sum_sq k hk] at e
    have : A h k / k = 1 / (2 * h) * (2 * h / k * A h k) := by field_simp
    rw [this, e]
    field_simp; ring
  have add : s h k + s k h = h * (k - 1) * (2 * k - 1) / (6 * k)
      + k * (h - 1) * (2 * h - 1) / (6 * h) - (k - 1) / 4 - (h - 1) / 4
      - (A h k / k + A k h / h) := by
    rw [step1 h k hk co, step1 k h hh co.symm]; ring
  rw [add, both]
  field_simp; ring

/-- The sum depends only on `h` modulo `k`. -/
theorem s_mod (h k : ℕ) (hk : 1 ≤ k) : s (h % k) k = s h k := by
  refine sum_congr rfl fun i _ => ?_
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have per (x : ℝ) (m : ℕ) : saw (x + m) = saw x := by
    have : (∃ a : ℤ, (a : ℝ) = x + m) ↔ ∃ a : ℤ, (a : ℝ) = x :=
      ⟨fun ⟨a, e⟩ => ⟨a - m, by push_cast; linarith⟩, fun ⟨a, e⟩ => ⟨a + m, by push_cast; linarith⟩⟩
    unfold saw
    by_cases c : ∃ a : ℤ, (a : ℝ) = x
    · rw [ite_eq_left (this.mpr c), ite_eq_left c]
    · rw [ite_eq_right (mt this.mp c), ite_eq_right c, Int.floor_add_natCast]
      push_cast; ring
  have e : (h * i : ℝ) / k = ((h % k : ℕ) * i : ℝ) / k + (h / k * i : ℕ) := by
    have : (h : ℝ) = k * (h / k : ℕ) + (h % k : ℕ) := by exact_mod_cast (Nat.div_add_mod h k).symm
    field_simp
    push_cast
    linear_combination (i : ℝ) * this
  rw [e, per]

theorem s_one (k : ℕ) : s k 1 = 0 := by simp [s]

/-- The example `s(1,k)`. -/
theorem one_s (k : ℕ) (hk : 1 ≤ k) : s 1 k = ((k : ℝ) - 1) * (k - 2) / (12 * k) := by
  have k0 : (k : ℝ) ≠ 0 := by positivity
  have := dedekind 1 k le_rfl hk (Nat.coprime_one_left k)
  rw [s_one, add_zero] at this
  rw [this]; push_cast; field_simp; ring

/-- The example `s(7,5) = s(2,5) = 0` and `s(5,7) = -1/14`. -/
theorem five_seven : s 7 5 = s 2 5 ∧ s 2 5 = 0 ∧ s 5 7 = -(1 / 14) := by
  have a : s 7 5 = s 2 5 := (s_mod 7 5 (by norm_num)).symm
  have b : s 2 5 = 0 := by
    rw [step1 2 5 (by norm_num) (by norm_num), A]
    norm_num [sum_Ico_succ_top]
  have c := dedekind 5 7 (by norm_num) (by norm_num) (by norm_num)
  rw [a, b] at c
  exact ⟨a, b, by norm_num at c ⊢; linarith⟩

end Arche.Lessons.LatticePolytopes.Dedekind

import Mathlib
import Arche.Lessons.Next.N12Chance.NoEqualWeights

/-! The positive integers that begin with the digit one. -/

noncomputable section
namespace Arche.Lessons.Next.N12Chance.FirstDigit
open Finset Filter Topology Arche.Lessons.Next.N12Chance.NoEqualWeights

/-- The positive integers whose decimal form begins with `1` (`Nat.digits` lists the digits from
the last one to the first one). -/
def D : Set ℕ := {n | 1 ≤ n ∧ (Nat.digits 10 n).getLast? = some 1}

/-- The even positive integers. -/
def A : Set ℕ := {n | 1 ≤ n ∧ Even n}

/-- For `i ≥ 1` the number `2i` is in `B` if it begins with `1`, and `2i - 1` is in `B` otherwise. -/
def B : Set ℕ := {n | ∃ i, 1 ≤ i ∧ ((2 * i ∈ D ∧ n = 2 * i) ∨ (2 * i ∉ D ∧ n = 2 * i - 1))}

/-- The numbers with `j + 1` digits that begin with `1` are `10^j, …, 2·10^j - 1`. -/
lemma mem_D (n : ℕ) : n ∈ D ↔ ∃ j, 10 ^ j ≤ n ∧ n < 2 * 10 ^ j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 10 with small | large
    · have right : (∃ j, 10 ^ j ≤ n ∧ n < 2 * 10 ^ j) ↔ n = 1 := by
        constructor
        · rintro ⟨j, a, b⟩
          cases j with
          | zero => omega
          | succ j =>
            have : 1 ≤ 10 ^ j := Nat.one_le_pow _ _ (by norm_num)
            rw [pow_succ] at a
            omega
        · rintro rfl
          exact ⟨0, by norm_num⟩
      rw [right]
      simp only [D, Set.mem_ofPred_eq]
      interval_cases n <;> simp
    · have step : n ∈ D ↔ n / 10 ∈ D := by
        have ne : Nat.digits 10 (n / 10) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
        simp only [D, Set.mem_ofPred_eq]
        rw [Nat.digits_def' (by norm_num) (by omega : 0 < n), List.getLast?_cons_of_ne_nil ne]
        have : 1 ≤ n ↔ 1 ≤ n / 10 := by omega
        rw [this]
      rw [step, ih (n / 10) (by omega)]
      constructor
      · rintro ⟨j, a, b⟩
        exact ⟨j + 1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
      · rintro ⟨j, a, b⟩
        cases j with
        | zero => omega
        | succ j =>
          rw [pow_succ] at a b
          exact ⟨j, by omega, by omega⟩

lemma apart {i j m : ℕ} (a : 10 ^ i ≤ m) (b : m < 2 * 10 ^ i) (c : 10 ^ j ≤ m)
    (d : m < 2 * 10 ^ j) : i = j := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := Nat.pow_le_pow_right (n := 10) (by norm_num) (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, pow_succ] at this
    omega
  · have := Nat.pow_le_pow_right (n := 10) (by norm_num) (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, pow_succ] at this
    omega

/-- If `n` lies between `2·10^(k-1) - 1` and `10^k - 1`, then `D` has `1 + 10 + ⋯ + 10^(k-1)`
elements up to `n`. -/
lemma count_D {k n : ℕ} (lo : ∀ j < k, 2 * 10 ^ j ≤ n + 1) (hi : n < 10 ^ k) :
    count D n = ∑ j ∈ range k, 10 ^ j := by
  classical
  have eq : count D n = #((range k).biUnion fun j => Ico (10 ^ j) (2 * 10 ^ j)) := by
    unfold count
    congr 1
    ext m
    simp only [mem_filter, mem_Icc, mem_biUnion, mem_range, mem_Ico, mem_D]
    constructor
    · rintro ⟨⟨-, b⟩, j, c, d⟩
      exact ⟨j, (Nat.pow_lt_pow_iff_right (by norm_num)).1 (c.trans_lt (b.trans_lt hi)), c, d⟩
    · rintro ⟨j, a, c, d⟩
      have := lo j a
      have : 1 ≤ 10 ^ j := Nat.one_le_pow _ _ (by norm_num)
      exact ⟨⟨by omega, by omega⟩, j, c, d⟩
  rw [eq, card_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [Nat.card_Ico]
    omega
  · intro i _ j _ ij
    refine Finset.disjoint_left.2 fun m a b => ij ?_
    rw [mem_Ico] at a b
    exact apart a.1 a.2 b.1 b.2

/-- The even numbers that begin with `1`: there are `5·10^(j-1)` of them with `j + 1` digits for
`j ≥ 1`, and none with one digit. -/
lemma count_AD {k n : ℕ} (lo : ∀ j < k, 2 * 10 ^ (j + 1) ≤ n + 1) (hi : n < 10 ^ (k + 1)) :
    count (A ∩ D) n = ∑ j ∈ range k, 5 * 10 ^ j := by
  classical
  have eq : count (A ∩ D) n =
      #((range k).biUnion fun j => (Ico (5 * 10 ^ j) (10 ^ (j + 1))).image (2 * ·)) := by
    unfold count
    congr 1
    ext m
    simp only [mem_filter, mem_Icc, mem_biUnion, mem_range, mem_image, mem_Ico, Set.mem_inter_iff,
      mem_D, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, b⟩, ⟨-, i, e⟩, j, c, d⟩
      cases j with
      | zero => omega
      | succ j =>
        have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (c.trans_lt (b.trans_lt hi))
        rw [pow_succ] at c d
        exact ⟨j, by omega, i, ⟨by omega, by rw [pow_succ]; omega⟩, by omega⟩
    · rintro ⟨j, a, i, ⟨c, d⟩, rfl⟩
      have := lo j a
      have : 1 ≤ 10 ^ j := Nat.one_le_pow _ _ (by norm_num)
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, even_two_mul i⟩, j + 1, ?_, by omega⟩
      rw [pow_succ]
      omega
  rw [eq, card_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [card_image_of_injective _ fun a b h => by simpa using h, Nat.card_Ico, pow_succ]
    omega
  · intro i _ j _ ij
    refine Finset.disjoint_left.2 fun m a b => ij ?_
    simp only [mem_image, mem_Ico] at a b
    obtain ⟨x, ⟨x1, x2⟩, rfl⟩ := a
    obtain ⟨y, ⟨y1, y2⟩, e⟩ := b
    have := apart (i := i + 1) (j := j + 1) (m := 2 * x) (by rw [pow_succ]; omega) (by omega)
      (by rw [pow_succ]; omega) (by omega)
    omega

lemma geometric (k : ℕ) : ((∑ j ∈ range k, 10 ^ j : ℕ) : ℝ) = (10 ^ k - 1) / 9 := by
  push_cast
  rw [geom_sum_eq (by norm_num)]
  norm_num

lemma one_le_ten (k : ℕ) : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by norm_num)

lemma le_ten {j k : ℕ} (h : j ≤ k) : 10 ^ j ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) h

/-- Up to `10^k - 1` the part of `D` is exactly `1/9`. -/
lemma part_D_low {k : ℕ} (hk : 1 ≤ k) : part D (10 ^ k - 1) = 1 / 9 := by
  have c := count_D (k := k) (n := 10 ^ k - 1) (fun j hj => by
    have := le_ten (Nat.succ_le_of_lt hj)
    rw [Nat.succ_eq_add_one, pow_succ] at this
    omega) (by have := one_le_ten k; omega)
  unfold part
  rw [c, geometric, Nat.cast_sub (one_le_ten k)]
  push_cast
  have : (1 : ℝ) < 10 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have : (10 : ℝ) ^ k - 1 ≠ 0 := by linarith
  field_simp

/-- Up to `2·10^k - 1` the part of `D` is `(10^(k+1) - 1) / (9 (2·10^k - 1))`. -/
lemma part_D_high (k : ℕ) :
    part D (2 * 10 ^ k - 1) = (10 ^ (k + 1) - 1) / (9 * (2 * 10 ^ k - 1)) := by
  have p := one_le_ten k
  have c := count_D (k := k + 1) (n := 2 * 10 ^ k - 1) (fun j hj => by
    have := le_ten (Nat.le_of_lt_succ hj)
    omega) (by rw [pow_succ]; omega)
  unfold part
  rw [c, geometric, Nat.cast_sub (by omega)]
  push_cast
  rw [div_div]

lemma part_AD_low (k : ℕ) :
    part (A ∩ D) (10 ^ (k + 1) - 1) = 5 * ((10 ^ k - 1) / 9) / (10 ^ (k + 1) - 1) := by
  have c := count_AD (k := k) (n := 10 ^ (k + 1) - 1) (fun j hj => by
    have := le_ten (show j + 1 + 1 ≤ k + 1 by omega)
    rw [pow_succ _ (j + 1)] at this
    omega) (by have := one_le_ten (k + 1); omega)
  unfold part
  rw [c, ← mul_sum, Nat.cast_mul, geometric, Nat.cast_sub (one_le_ten (k + 1))]
  push_cast
  rfl

lemma part_AD_high (k : ℕ) :
    part (A ∩ D) (2 * 10 ^ k - 1) = 5 * ((10 ^ k - 1) / 9) / (2 * 10 ^ k - 1) := by
  have p := one_le_ten k
  have c := count_AD (k := k) (n := 2 * 10 ^ k - 1) (fun j hj => by
    have := le_ten (Nat.succ_le_of_lt hj)
    rw [Nat.succ_eq_add_one] at this
    omega) (by rw [pow_succ]; omega)
  unfold part
  rw [c, ← mul_sum, Nat.cast_mul, geometric, Nat.cast_sub (by omega)]
  push_cast
  rfl

/-- Quotients of the kind `(a·10^k - b) / (c·10^k - d)` tend to `a / c`. -/
lemma quotient (a b c d : ℝ) (hc : c ≠ 0) :
    Tendsto (fun k : ℕ => (a * 10 ^ k - b) / (c * 10 ^ k - d)) atTop (𝓝 (a / c)) := by
  have z : Tendsto (fun k : ℕ => (1 / 10 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have t := ((z.const_mul b).const_sub a).div ((z.const_mul d).const_sub c) (by simpa using hc)
  simp only [mul_zero, sub_zero] at t
  refine t.congr fun k => ?_
  have p : (10 : ℝ) ^ k ≠ 0 := by positivity
  rw [Pi.div_apply, ← mul_div_mul_right (a - b * (1 / 10) ^ k) _ p, sub_mul, sub_mul, mul_assoc, mul_assoc,
    ← mul_pow]
  norm_num

lemma low_top : Tendsto (fun k => 10 ^ (k + 1) - 1) atTop (atTop : Filter ℕ) :=
  tendsto_atTop_mono (fun k => by
    have := (Nat.lt_pow_self (n := k + 1) (a := 10) (by norm_num)); simp only [id]; omega) tendsto_id

lemma high_top : Tendsto (fun k => 2 * 10 ^ k - 1) atTop (atTop : Filter ℕ) :=
  tendsto_atTop_mono (fun k => by
    have := (Nat.lt_pow_self (n := k) (a := 10) (by norm_num)); simp only [id]; omega) tendsto_id

/-- Two different limits along two sequences exclude a share. -/
lemma no_share {S : Set ℕ} {a b : ℝ} (ab : a ≠ b)
    (low : Tendsto (fun k => part S (10 ^ (k + 1) - 1)) atTop (𝓝 a))
    (high : Tendsto (fun k => part S (2 * 10 ^ k - 1)) atTop (𝓝 b)) : ¬∃ s, HasShare S s := by
  rintro ⟨s, h⟩
  exact ab ((tendsto_nhds_unique low (h.comp low_top)).trans
    (tendsto_nhds_unique (h.comp high_top) high))

lemma D_low : Tendsto (fun k => part D (10 ^ (k + 1) - 1)) atTop (𝓝 (1 / 9)) :=
  tendsto_const_nhds.congr fun _ => (part_D_low (by omega)).symm

lemma D_high : Tendsto (fun k => part D (2 * 10 ^ k - 1)) atTop (𝓝 (5 / 9)) := by
  have q := quotient 10 1 18 9 (by norm_num)
  rw [show (10 : ℝ) / 18 = 5 / 9 by norm_num] at q
  refine q.congr fun k => ?_
  rw [part_D_high]
  congr 1 <;> ring

/-- Step 1: the set `D` has no share. -/
lemma D_no_share : ¬∃ s, HasShare D s := no_share (by norm_num) D_low D_high

/-- A set with exactly one of the numbers `2i - 1` and `2i` for each `i ≥ 1` has `i` elements up to
`2i`, hence between `(n - 1)/2` and `(n + 1)/2` elements up to `n`. -/
lemma half_count {S : Set ℕ} (one : ∀ i, 2 * i + 1 ∈ S ↔ 2 * i + 2 ∉ S) (n : ℕ) :
    n ≤ 2 * count S n + 1 ∧ 2 * count S n ≤ n + 1 := by
  have even : ∀ i, count S (2 * i) = i := fun i => by
    induction i with
    | zero => exact count_zero S
    | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, count_succ, count_succ, ih]
      have := one i
      by_cases h : 2 * i + 1 + 1 ∈ S
      · have h' : 2 * i + 1 ∉ S := fun a => this.1 a h
        simp [h, h']
      · have h' : 2 * i + 1 ∈ S := this.2 h
        simp [h, h']
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [even]; omega
  · rw [count_succ, even]; split <;> omega

lemma half_share {S : Set ℕ} (one : ∀ i, 2 * i + 1 ∈ S ↔ 2 * i + 2 ∉ S) :
    HasShare S (1 / 2) := by
  have z : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 / (n : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    rwa [mul_zero] at this
  have lo := z.const_sub (1 / 2)
  have hi := z.const_add (1 / 2)
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_ <;>
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨a, b⟩ := half_count one n
    have a' : (n : ℝ) ≤ 2 * count S n + 1 := by exact_mod_cast a
    have b' : 2 * (count S n : ℝ) ≤ n + 1 := by exact_mod_cast b
    unfold part
    first
      | rw [le_div_iff₀ n0]; field_simp; linarith
      | rw [div_le_iff₀ n0]; field_simp; linarith

lemma A_share : HasShare A (1 / 2) := half_share fun i => by
  simp only [A, Set.mem_ofPred_eq, Nat.even_iff]
  omega

lemma even_B (i : ℕ) : 2 * i + 2 ∈ B ↔ 2 * i + 2 ∈ D := by
  constructor
  · rintro ⟨j, hj, ⟨h, e⟩ | ⟨-, e⟩⟩
    · exact e ▸ h
    · omega
  · exact fun h => ⟨i + 1, by omega, .inl ⟨h, by ring⟩⟩

lemma odd_B (i : ℕ) : 2 * i + 1 ∈ B ↔ 2 * i + 2 ∉ D := by
  constructor
  · rintro ⟨j, hj, ⟨-, e⟩ | ⟨h, e⟩⟩
    · omega
    · rwa [show 2 * i + 2 = 2 * j by omega]
  · exact fun h => ⟨i + 1, by omega, .inr ⟨h, by omega⟩⟩

lemma B_share : HasShare B (1 / 2) := half_share fun i => by rw [even_B, odd_B]

/-- `A ∩ B` consists of the even numbers that begin with `1`. -/
lemma A_inter_B : A ∩ B = A ∩ D := by
  ext n
  refine and_congr_right fun ⟨h, e⟩ => ?_
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 2 := by
    obtain ⟨i, hi⟩ := e
    exact ⟨i - 1, by omega⟩
  exact even_B i

lemma AB_low : Tendsto (fun k => part (A ∩ B) (10 ^ (k + 1) - 1)) atTop (𝓝 (1 / 18)) := by
  have q := quotient 5 5 90 9 (by norm_num)
  rw [show (5 : ℝ) / 90 = 1 / 18 by norm_num] at q
  refine q.congr fun k => ?_
  rw [A_inter_B, part_AD_low, mul_div_assoc', div_div]
  congr 1 <;> ring

lemma AB_high : Tendsto (fun k => part (A ∩ B) (2 * 10 ^ k - 1)) atTop (𝓝 (5 / 18)) := by
  refine (quotient 5 5 18 9 (by norm_num)).congr fun k => ?_
  rw [A_inter_B, part_AD_high, mul_div_assoc', div_div]
  congr 1 <;> ring

/-- `x.prob.chance.first-digit.solution`: (a) with the two values of the part, (b) with the set of
the answer, and for (c) the fact that the sets with a share are not closed under intersection. -/
theorem first_digit :
    ((∀ k, 1 ≤ k → part D (10 ^ k - 1) = 1 / 9) ∧
      (∀ k, part D (2 * 10 ^ k - 1) = (10 ^ (k + 1) - 1) / (9 * (2 * 10 ^ k - 1))) ∧
      Tendsto (fun k => part D (2 * 10 ^ k - 1)) atTop (𝓝 (5 / 9)) ∧ ¬∃ s, HasShare D s) ∧
    (B ⊆ Set.Ici 1 ∧ HasShare A (1 / 2) ∧ HasShare B (1 / 2) ∧
      Tendsto (fun k => part (A ∩ B) (10 ^ (k + 1) - 1)) atTop (𝓝 (1 / 18)) ∧
      Tendsto (fun k => part (A ∩ B) (2 * 10 ^ k - 1)) atTop (𝓝 (5 / 18)) ∧
      ¬∃ s, HasShare (A ∩ B) s) ∧
    ¬∀ S T : Set ℕ, S ⊆ Set.Ici 1 → T ⊆ Set.Ici 1 → (∃ s, HasShare S s) → (∃ t, HasShare T t) →
      ∃ u, HasShare (S ∩ T) u := by
  have none : ¬∃ s, HasShare (A ∩ B) s := no_share (by norm_num) AB_low AB_high
  have pos : B ⊆ Set.Ici 1 := by
    rintro n ⟨i, hi, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> simp only [Set.mem_Ici] <;> omega
  exact ⟨⟨fun k => part_D_low, part_D_high, D_high, D_no_share⟩,
    ⟨pos, A_share, B_share, AB_low, AB_high, none⟩,
    fun h => none (h A B (fun n hn => hn.1) pos ⟨_, A_share⟩ ⟨_, B_share⟩)⟩

end Arche.Lessons.Next.N12Chance.FirstDigit

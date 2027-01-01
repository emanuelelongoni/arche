import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Cast.Field
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral

set_option autoImplicit false

open Finset Nat Filter Topology

namespace Arche.Developments.TheGenerousBank.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.series.e.the-generous-bank`, stated in the exercise
"Other numbers, the same proof" and its margin note.
-/

lemma summable_inv : Summable fun k : ℕ => 1 / (k ! : ℝ) := by
  simpa using NormedSpace.expSeries_div_summable (1 : ℝ)

/-- What is missing from the sum of all `1/k!` after the term `1/q!` is less than `1/(q! q)`. -/
lemma missing (q : ℕ) (hq : 1 ≤ q) :
    ∑' k : ℕ, 1 / ((k + (q + 1))! : ℝ) < 1 / (q ! : ℝ) * (1 / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have sm : Summable fun k : ℕ => 1 / ((k + (q + 1))! : ℝ) :=
    (summable_nat_add_iff (q + 1)).2 summable_inv
  have g : HasSum (fun k : ℕ => 1 / (q ! : ℝ) * (1 / ((q : ℝ) + 1) ^ (k + 1)))
      (1 / (q ! : ℝ) * (1 / q)) := by
    have h := (hasSum_geometric_of_lt_one (r := 1 / ((q : ℝ) + 1)) (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith))).mul_left (1 / ((q : ℝ) + 1))
    convert h.mul_left (1 / (q ! : ℝ)) using 1
    · ext k
      rw [pow_succ, div_pow, one_pow]
      field_simp
    · congr 1
      have h1 : 1 - 1 / ((q : ℝ) + 1) = q / (q + 1) := by field_simp; ring
      rw [h1, inv_div]
      field_simp
  rw [← g.tsum_eq]
  refine sm.tsum_lt_tsum (i := 1) (fun k => ?_) ?_ g.summable
  · rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h := Nat.factorial_mul_pow_le_factorial (m := q) (n := k + 1)
    rw [show q + (k + 1) = k + (q + 1) by ring] at h
    exact_mod_cast h
  · rw [one_div_mul_one_div]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have h : q ! * (q + 1) ^ (1 + 1) < (1 + (q + 1))! := by
      rw [show 1 + (q + 1) = q + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      rw [show (q + 1 + 1) * ((q + 1) * q !) = q ! * (q + 1) ^ (1 + 1) + (q + 1) * (q !) by ring]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos q) (Nat.factorial_pos q))
    exact_mod_cast h

/-- No whole number lies strictly between -1 and 1 except 0. -/
lemma eq_zero_of_abs_lt (z : ℤ) (h : |(z : ℝ)| < 1) : z = 0 := by
  rw [← Int.abs_lt_one_iff]
  exact_mod_cast h

/-- The proof of the text for `e`, for a sum of terms `c k / k!` with whole numbers `c k` between
-1 and 1: it needs only that the rest after the term number `q` is never 0. -/
lemma criterion (c : ℕ → ℤ) (hc : ∀ k, |(c k : ℝ)| ≤ 1)
    (h : ∀ q : ℕ, 1 ≤ q → ∑' k : ℕ, (c (k + (q + 1)) : ℝ) / (k + (q + 1))! ≠ 0) :
    Irrational (∑' k : ℕ, (c k : ℝ) / k !) := by
  have b (k : ℕ) : ‖(c k : ℝ) / (k ! : ℝ)‖ ≤ 1 / (k ! : ℝ) := by
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    gcongr
    exact hc k
  have sm : Summable fun k : ℕ => (c k : ℝ) / k ! := Summable.of_norm_bounded summable_inv b
  rintro ⟨r, hr⟩
  set q := r.den with hq
  have q1 : 1 ≤ q := r.den_pos
  have f : (0 : ℝ) < q ! := by positivity
  have split := sm.sum_add_tsum_nat_add (q + 1)
  set R := ∑' k : ℕ, (c (k + (q + 1)) : ℝ) / (k + (q + 1))! with hR
  -- the rest is small
  have small : |R| < 1 / (q ! : ℝ) * (1 / q) := by
    refine lt_of_le_of_lt ?_ (missing q q1)
    exact tsum_of_norm_bounded ((summable_nat_add_iff (q + 1)).2 summable_inv).hasSum
      fun k => b (k + (q + 1))
  -- the first terms and the value are whole numbers after the multiplication
  have first : ((∑ k ∈ range (q + 1), c k * ((q ! / k ! : ℕ) : ℤ) : ℤ) : ℝ) =
      (q ! : ℝ) * ∑ k ∈ range (q + 1), (c k : ℝ) / k ! := by
    rw [mul_sum]
    rw [Int.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero (Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hk))]
    ring
  have value : ((((q - 1)! : ℕ) * r.num : ℤ) : ℝ) = (q ! : ℝ) * (r : ℝ) := by
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have e : (r : ℝ) = r.num / q := by exact_mod_cast (Rat.num_div_den r).symm
    rw [e, ← Nat.mul_factorial_pred (by omega : q ≠ 0)]
    push_cast
    field_simp
  have whole : (((((q - 1)! : ℕ) * r.num : ℤ) -
      ∑ k ∈ range (q + 1), c k * ((q ! / k ! : ℕ) : ℤ) : ℤ) : ℝ) = (q ! : ℝ) * R := by
    rw [Int.cast_sub, first, value, hr, ← split]
    ring
  have z := eq_zero_of_abs_lt _ (by
    rw [whole, abs_mul, abs_of_pos f]
    calc (q ! : ℝ) * |R| < (q ! : ℝ) * (1 / (q ! : ℝ) * (1 / q)) := by gcongr
      _ = 1 / q := by field_simp
      _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast q1) (by positivity))
  rw [z, Int.cast_zero] at whole
  exact h q q1 ((mul_eq_zero.1 whole.symm).resolve_left f.ne')

/-- The rest of the alternating series after the term number `q`, without its sign, is more than 0
and at most its first term. -/
lemma alternating (q : ℕ) :
    0 < (-1) ^ (q + 1) * ∑' k : ℕ, (-1 : ℝ) ^ (k + (q + 1)) / (k + (q + 1))! ∧
    (-1) ^ (q + 1) * ∑' k : ℕ, (-1 : ℝ) ^ (k + (q + 1)) / (k + (q + 1))! ≤ 1 / (q + 1)! := by
  have sm : Summable fun k : ℕ => (-1 : ℝ) ^ k * (1 / ((k + (q + 1))! : ℝ)) := by
    refine Summable.of_norm_bounded ((summable_nat_add_iff (q + 1)).2 summable_inv) fun k => ?_
    simp
  have e : (-1) ^ (q + 1) * ∑' k : ℕ, (-1 : ℝ) ^ (k + (q + 1)) / (k + (q + 1))! =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / ((k + (q + 1))! : ℝ)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have s : (-1 : ℝ) ^ (q + 1) * (-1) ^ (q + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [pow_add]
    linear_combination ((-1 : ℝ) ^ k / (k + (q + 1))!) * s
  have anti : Antitone fun k : ℕ => 1 / ((k + (q + 1))! : ℝ) := fun a b hab =>
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.add_le_add_right hab _))
  have lim := sm.hasSum.tendsto_sum_nat
  rw [e]
  constructor
  · refine lt_of_lt_of_le ?_ (anti.alternating_series_le_tendsto lim 1)
    have : 1 / ((1 + (q + 1))! : ℝ) < 1 / ((q + 1)! : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity)
        (by exact_mod_cast (Nat.factorial_lt (Nat.succ_pos q)).2 (by omega))
    simp only [mul_one, sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, zero_add,
      one_mul]
    linarith
  · simpa using anti.tendsto_le_alternating_series lim 0

/-- The number of the last part: digits 0 and 1 after the point, with 1 at the places `k!`. -/
noncomputable def clever : ℝ := ∑' k : ℕ, 1 / (10 : ℝ) ^ (k + 1)!

/-- What is missing from it after the first `k` digits 1, so after the place `k!`. -/
noncomputable def cleverRest (k : ℕ) : ℝ :=
  clever - ∑ i ∈ range k, 1 / (10 : ℝ) ^ (i + 1)!

lemma liouville_eq : liouvilleNumber 10 = 1 / 10 + clever := by
  rw [liouvilleNumber, (LiouvilleNumber.summable (by norm_num)).tsum_eq_zero_add]
  simp [clever]

lemma cleverRest_eq (k : ℕ) : cleverRest k = LiouvilleNumber.remainder 10 k := by
  have h := LiouvilleNumber.partialSum_add_remainder (m := 10) (by norm_num) k
  rw [liouville_eq, LiouvilleNumber.partialSum, sum_range_succ'] at h
  simp only [Nat.factorial_zero, pow_one] at h
  rw [cleverRest]
  linarith

/-- After the multiplication of the text the rest lies strictly between 0 and 1. -/
lemma clever_small (q k : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) (h : q < 10 ^ k !) :
    0 < (q : ℝ) * 10 ^ k ! * cleverRest k ∧ (q : ℝ) * 10 ^ k ! * cleverRest k < 1 := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h' : (q : ℝ) < 10 ^ k ! := by exact_mod_cast h
  rw [cleverRest_eq]
  refine ⟨mul_pos (by positivity) (LiouvilleNumber.remainder_pos (by norm_num) k), ?_⟩
  set T : ℝ := 10 ^ k ! with hT
  have T1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have T0 : 0 < T := by linarith
  calc (q : ℝ) * T * LiouvilleNumber.remainder 10 k < q * T * (1 / T ^ k) := by
        gcongr
        exact LiouvilleNumber.remainder_lt k (by norm_num)
    _ ≤ q * T * (1 / T ^ 2) := by gcongr
    _ = q / T := by field_simp
    _ < 1 := (div_lt_one T0).2 h'

/-- By the argument of the text the number is not a fraction. -/
lemma clever_irrational : Irrational clever := by
  rintro ⟨r, hr⟩
  obtain ⟨k, hk, hq⟩ : ∃ k, 2 ≤ k ∧ r.den < 10 ^ k ! := by
    refine ⟨r.den + 2, by omega, ?_⟩
    calc r.den < 10 ^ r.den := Nat.lt_pow_self (by norm_num)
      _ ≤ 10 ^ (r.den + 2)! := Nat.pow_le_pow_right (by norm_num)
          ((Nat.le_add_right _ 2).trans (Nat.self_le_factorial _))
  obtain ⟨lo, hi⟩ := clever_small r.den k r.den_pos hk hq
  have first : ((∑ i ∈ range k, 10 ^ ((k !) - (i + 1)!) : ℤ) : ℝ) =
      10 ^ k ! * ∑ i ∈ range k, 1 / (10 : ℝ) ^ (i + 1)! := by
    rw [mul_sum]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    rw [pow_sub₀ _ (by norm_num) (Nat.factorial_le (by have := mem_range.1 hi; omega)), one_div]
  have e : (r.den : ℝ) * r = r.num := by exact_mod_cast Rat.den_mul_eq_num r
  have whole : ((r.num * 10 ^ (k !) - r.den * ∑ i ∈ range k, 10 ^ ((k !) - (i + 1)!) : ℤ) : ℝ) =
      (r.den : ℝ) * 10 ^ k ! * cleverRest k := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, first, ← e, cleverRest, ← hr]
    push_cast
    ring
  rw [← whole] at lo hi
  have z := eq_zero_of_abs_lt _ (by rwa [abs_of_pos lo])
  rw [z] at lo
  simp at lo

lemma clever_transcendental : Transcendental ℤ clever := by
  intro h
  refine transcendental_liouvilleNumber (m := 10) (by norm_num) ?_
  have t : IsAlgebraic ℤ (1 / 10 : ℝ) := by
    rw [IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ]
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 / 10)
  have e := liouville_eq
  push_cast
  rw [e]
  exact t.add h

/-- The claim `m6`. -/
theorem certificate :
    -- 1. the alternating series converges; its rest after the term number `q`, multiplied by `q!`,
    -- is, without its sign, more than 0 and at most `1/(q+1)`; the value is not a fraction
    (Summable (fun k : ℕ => (-1 : ℝ) ^ k / k !) ∧
      (∀ q : ℕ, 0 < (-1) ^ (q + 1) * ((q ! : ℝ) *
          (∑' k : ℕ, (-1 : ℝ) ^ k / (k !) - ∑ k ∈ range (q + 1), (-1 : ℝ) ^ k / k !)) ∧
        (-1) ^ (q + 1) * ((q ! : ℝ) *
          (∑' k : ℕ, (-1 : ℝ) ^ k / (k !) - ∑ k ∈ range (q + 1), (-1 : ℝ) ^ k / k !)) ≤
            1 / (q + 1)) ∧
      Irrational (∑' k : ℕ, (-1 : ℝ) ^ k / k !)) ∧
    -- 2. whatever is struck out of the sum of all `1/k!`, if infinitely many terms stay, then the
    -- value is not a fraction
    (∀ A : Set ℕ, A.Infinite →
      Summable (fun k : A => 1 / ((k : ℕ)! : ℝ)) ∧ Irrational (∑' k : A, 1 / ((k : ℕ)! : ℝ))) ∧
    -- 3. 1/2 + 1/4 + ... = 1, and `2^m` times the rest after `m` terms is 1
    (HasSum (fun k : ℕ => 1 / (2 : ℝ) ^ (k + 1)) 1 ∧
      ∀ m : ℕ, 2 ^ m * (1 - ∑ k ∈ range m, 1 / (2 : ℝ) ^ (k + 1)) = 1 ∧
        2 ^ m * ∑' k : ℕ, 1 / (2 : ℝ) ^ (k + m + 1) = 1) ∧
    -- 4. the sum of `10^(-k!)` for `k ≥ 1`: the bounds of the text, for the first `k` digits 1;
    -- the number is not a fraction, and it is not a root of a polynomial with integer
    -- coefficients, positive or negative, that are not all 0
    (Summable (fun k : ℕ => 1 / (10 : ℝ) ^ (k + 1)!) ∧
      (∀ k : ℕ, 0 < cleverRest k ∧ cleverRest k < 2 / 10 ^ (k + 1)!) ∧
      (∀ q k : ℕ, 1 ≤ q → 2 ≤ k → q < 10 ^ k ! →
        0 < (q : ℝ) * 10 ^ k ! * cleverRest k ∧ (q : ℝ) * 10 ^ k ! * cleverRest k < 1) ∧
      Irrational clever ∧ Transcendental ℤ clever) := by
  have sa : Summable (fun k : ℕ => (-1 : ℝ) ^ k / k !) :=
    Summable.of_norm_bounded summable_inv fun k => by simp
  have geo : HasSum (fun k : ℕ => 1 / (2 : ℝ) ^ (k + 1)) 1 := by
    convert hasSum_geometric_two' (1 : ℝ) using 2 with k
    rw [pow_succ]
    field_simp
  have fin (m : ℕ) : 2 ^ m * (1 - ∑ k ∈ range m, 1 / (2 : ℝ) ^ (k + 1)) = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ← sub_sub, mul_sub, pow_succ, mul_right_comm, ih]
      field_simp
      norm_num
  refine ⟨⟨sa, fun q => ?_, ?_⟩, fun A hA => ⟨summable_inv.comp_injective Subtype.val_injective, ?_⟩,
    ⟨geo, fun m => ⟨fin m, ?_⟩⟩,
    ⟨?_, fun k => ⟨?_, ?_⟩, clever_small, clever_irrational, clever_transcendental⟩⟩
  · have e : ∑' k : ℕ, (-1 : ℝ) ^ k / (k !) - ∑ k ∈ range (q + 1), (-1 : ℝ) ^ k / k ! =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + (q + 1)) / (k + (q + 1))! := by
      rw [← sa.sum_add_tsum_nat_add (q + 1)]
      ring
    obtain ⟨lo, hi⟩ := alternating q
    have f : (0 : ℝ) < q ! := by positivity
    rw [e, mul_left_comm]
    refine ⟨mul_pos f lo, (mul_le_mul_of_nonneg_left hi f.le).trans_eq ?_⟩
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  · have h := criterion (fun k => (-1) ^ k) (fun k => by simp) fun q _ => by
      have := (alternating q).1
      push_cast
      exact fun h => by simp [h] at this
    simpa using h
  · classical
    have h := criterion (fun k => if k ∈ A then 1 else 0) (fun k => by split_ifs <;> simp)
      fun q _ => by
        obtain ⟨j, hj, hqj⟩ := hA.exists_gt q
        have nn (k : ℕ) : (0 : ℝ) ≤ ((if k + (q + 1) ∈ A then 1 else 0 : ℤ) : ℝ) /
            (k + (q + 1))! := by split_ifs <;> simp
        refine (Summable.tsum_pos ?_ nn (j - (q + 1)) ?_).ne'
        · refine Summable.of_nonneg_of_le nn (fun k => ?_)
            ((summable_nat_add_iff (q + 1)).2 summable_inv)
          gcongr
          split_ifs <;> simp
        · rw [Nat.sub_add_cancel hqj, ite_eq_left hj]
          simp only [Int.cast_one]
          positivity
    rw [tsum_subtype A fun k : ℕ => 1 / (k ! : ℝ)]
    convert h using 3 with k
    by_cases hk : k ∈ A <;> simp [hk]
  · refine (congrArg (2 ^ m * ·) ?_).trans (fin m)
    have h := geo.summable.sum_add_tsum_nat_add m
    rw [geo.tsum_eq] at h
    linarith
  · exact (summable_nat_add_iff 1).2 (LiouvilleNumber.summable (m := 10) (by norm_num))
  · rw [cleverRest_eq]
    exact LiouvilleNumber.remainder_pos (by norm_num) k
  · rw [cleverRest_eq]
    refine (LiouvilleNumber.remainder_lt' k (by norm_num)).trans_le ?_
    rw [mul_one_div]
    gcongr
    norm_num

end Arche.Developments.TheGenerousBank.Claim6

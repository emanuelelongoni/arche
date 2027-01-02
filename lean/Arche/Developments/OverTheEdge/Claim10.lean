import Arche.Lessons.Series.MissingDigit
import Arche.Lessons.Series.Harmonic

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim10

open Filter Finset Topology

/-!
Certificate for the claim `m10` of `dev.ana.series.blocks.over-the-edge`, the problem "Without the
nine". `Nat.digits 10 n` is the list of the decimal digits of `n`.
-/

/-- The numbers with `d` decimal digits, for `d ≥ 1` the positive ones. (The number 0 has the empty
list of digits here.) -/
def long (d : ℕ) : Set ℕ := {n | (Nat.digits 10 n).length = d}

/-- The numbers with `d` decimal digits, none of which is 9. -/
def noNine (d : ℕ) : Set ℕ := {n | (Nat.digits 10 n).length = d ∧ 9 ∉ Nat.digits 10 n}

/-- The numbers with `k + 1` digits are those from `10^k` to `10^(k+1) - 1`. -/
theorem length_iff (k n : ℕ) :
    (Nat.digits 10 n).length = k + 1 ↔ 10 ^ k ≤ n ∧ n < 10 ^ (k + 1) := by
  have a := Nat.lt_digits_length_iff (b := 10) (k := k) (by norm_num) n
  have b := Nat.digits_length_le_iff (b := 10) (k := k + 1) (by norm_num) n
  omega

theorem long_eq (k : ℕ) : long (k + 1) = (Ico (10 ^ k) (10 ^ (k + 1)) : Finset ℕ) := by
  ext n
  simp [long, length_iff]

theorem card_long (k : ℕ) : (long (k + 1)).ncard = 9 * 10 ^ k := by
  rw [long_eq, Set.ncard_coe_finset, Nat.card_Ico, pow_succ]
  omega

/-- A number with `k + 2` digits and no 9 is a number with `k + 1` digits and no 9, followed by one
of the digits 0, ..., 8. -/
theorem noNine_succ (k : ℕ) :
    noNine (k + 2) = (fun p : ℕ × ℕ => p.2 + 10 * p.1) '' (noNine (k + 1) ×ˢ Set.Iio 9) := by
  ext n
  simp only [noNine, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Iio, Prod.exists]
  constructor
  · rintro ⟨hl, hd⟩
    have hn : n ≠ 0 := by rintro rfl; simp at hl
    rw [Nat.digits_def' (by norm_num) (by omega : 0 < n)] at hl hd
    simp only [List.length_cons, List.mem_cons, not_or] at hl hd
    exact ⟨n / 10, n % 10, ⟨⟨by omega, hd.2⟩, by omega⟩, Nat.mod_add_div n 10⟩
  · rintro ⟨m, r, ⟨⟨hl, hd⟩, hr⟩, rfl⟩
    have hm : m ≠ 0 := by rintro rfl; simp at hl
    rw [Nat.digits_add 10 (by norm_num) r m (by omega) (Or.inr hm)]
    simp only [List.length_cons, List.mem_cons, not_or]
    exact ⟨by omega, by omega, hd⟩

/-- Eight choices for the first digit, nine for each other one. -/
theorem card_noNine (k : ℕ) : (noNine (k + 1)).ncard = 8 * 9 ^ k := by
  induction k with
  | zero =>
    have : noNine (0 + 1) = ((Ico 1 10).filter fun n => 9 ∉ Nat.digits 10 n : Finset ℕ) := by
      ext n
      simp only [noNine, length_iff, Set.mem_ofPred_eq, coe_filter, mem_Ico]
      norm_num
    rw [this, Set.ncard_coe_finset]
    decide
  | succ k ih =>
    rw [noNine_succ, Set.InjOn.ncard_image, Set.ncard_prod, ih, pow_succ, mul_assoc]
    · congr 2
      rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
    · rintro ⟨m, r⟩ ⟨-, hr⟩ ⟨m', r'⟩ ⟨-, hr'⟩ e
      simp only [Set.mem_Iio] at hr hr' e
      ext <;> simp only <;> omega

/-- The claim `m10`. -/
theorem certificate :
    -- the numbers with `d` digits and no 9
    (∀ d : ℕ, 1 ≤ d → (noNine d).ncard = 8 * 9 ^ (d - 1)) ∧
    -- the sum over the positive whole numbers without a 9 has a value, at most 80
    (Summable (fun n : {n : ℕ | 1 ≤ n ∧ 9 ∉ Nat.digits 10 n} => 1 / ((n : ℕ) : ℝ)) ∧
      ∑' n : {n : ℕ | 1 ≤ n ∧ 9 ∉ Nat.digits 10 n}, 1 / ((n : ℕ) : ℝ) ≤ 80) ∧
    -- the sum over those with a 9 has none
    ¬ Summable (fun n : {n : ℕ | 1 ≤ n ∧ 9 ∈ Nat.digits 10 n} => 1 / ((n : ℕ) : ℝ)) ∧
    -- the part of the numbers with `d` digits that has no 9
    (∀ d : ℕ, 1 ≤ d → (long d).ncard = 9 * 10 ^ (d - 1) ∧ noNine d ⊆ long d ∧
      ((noNine d).ncard : ℝ) / (long d).ncard = 8 / 9 * (9 / 10) ^ (d - 1)) ∧
    -- tends to 0, and is less than one in thirty thousand for a hundred digits
    Tendsto (fun d => ((noNine d).ncard : ℝ) / (long d).ncard) atTop (𝓝 0) ∧
    ((noNine 100).ncard : ℝ) / (long 100).ncard < 1 / 30000 := by
  have ratio (k : ℕ) : ((noNine (k + 1)).ncard : ℝ) / (long (k + 1)).ncard =
      8 / 9 * (9 / 10) ^ k := by
    rw [card_noNine, card_long, div_pow]
    push_cast
    field_simp
  have without : Set.indicator {n : ℕ | 1 ≤ n ∧ 9 ∉ Nat.digits 10 n} (fun n => 1 / (n : ℝ)) =
      Arche.Lessons.Series.MissingDigit.term := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Arche.Lessons.Series.MissingDigit.term]
    · simp [Set.indicator_apply, Arche.Lessons.Series.MissingDigit.term,
        show 1 ≤ n from hn]
  obtain ⟨-, hs, h80⟩ := Arche.Lessons.Series.MissingDigit.missingDigit
  refine ⟨fun d hd => ?_, ⟨?_, ?_⟩, fun h => ?_, fun d hd => ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
    exact card_noNine k
  · exact summable_subtype_iff_indicator.2 (without ▸ hs)
  · rw [tsum_subtype {n : ℕ | 1 ≤ n ∧ 9 ∉ Nat.digits 10 n} fun n : ℕ => 1 / (n : ℝ), without]
    exact h80
  · have h' := (summable_subtype_iff_indicator (f := fun n : ℕ => 1 / (n : ℝ))).1 h
    have sum := h'.add (without ▸ hs)
    have all : Summable fun n : ℕ => 1 / (n : ℝ) := by
      refine sum.congr fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · by_cases h9 : 9 ∈ Nat.digits 10 n <;>
          simp [h9, show 1 ≤ n from hn]
    refine Arche.Lessons.Series.Harmonic.blocks.2.1 ?_
    refine ((summable_nat_add_iff 1).2 all).congr fun n => ?_
    simp [Arche.Lessons.Series.Harmonic.term]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
    exact ⟨card_long k, fun n hn => hn.1, ratio k⟩
  · refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simp only [ratio]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num)).const_mul (8 / 9)
  · rw [ratio 99]
    norm_num

end Arche.Developments.OverTheEdge.Claim10

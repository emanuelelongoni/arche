import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! The number of digits that a counter changes. -/
namespace Arche.Lessons.Next.N13Machines.Counter
open List (replicate)

/-- The digit of `n` at the place `i`, counted from the end; empty places count as zeros. -/
def digit (b n i : ℕ) : ℕ := (Nat.digits b n).getD i 0

/-- The sum of the digits. -/
def s (b n : ℕ) : ℕ := (Nat.digits b n).sum

/-- The number of zeros at the end. -/
def z (b n : ℕ) : ℕ := ((Nat.digits b n).takeWhile (· = 0)).length

/-- The number of places where the digits of `m` and `n` differ. -/
noncomputable def changed (b m n : ℕ) : ℕ := {i | digit b m i ≠ digit b n i}.ncard

/-- The number of digits `b - 1` at the end. -/
def nines (b m : ℕ) : ℕ := ((Nat.digits b m).takeWhile (· = b - 1)).length

lemma ofDigits_nines {b : ℕ} (hb : 2 ≤ b) (r : ℕ) :
    Nat.ofDigits b (replicate r (b - 1)) + 1 = b ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

lemma ofDigits_zeros (b r : ℕ) : Nat.ofDigits b (replicate r 0) = 0 := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]; simp

/-- Step 1, the digits. If `m` ends with exactly `r` digits `b - 1`, the digit before them is some
`d < b - 1`, which may be a zero in an empty place. In `m + 1` the last `r` digits are `0`, this
digit is `d + 1`, and the others stay. -/
lemma shape {b : ℕ} (hb : 2 ≤ b) (m : ℕ) : ∃ d L, d < b - 1 ∧
    (Nat.digits b m = replicate (nines b m) (b - 1) ++ d :: L ∨
      d = 0 ∧ L = [] ∧ Nat.digits b m = replicate (nines b m) (b - 1)) ∧
    Nat.digits b (m + 1) = replicate (nines b m) 0 ++ (d + 1) :: L := by
  set r := nines b m with hr
  have ht : (Nat.digits b m).takeWhile (· = b - 1) = replicate r (b - 1) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx => by
      simpa using List.all_eq_true.mp List.all_takeWhile x hx⟩
  have hs := List.takeWhile_append_dropWhile (p := (· = b - 1)) (l := Nat.digits b m)
  rw [ht] at hs
  have hlt : ∀ x ∈ Nat.digits b m, x < b := fun x hx => Nat.digits_lt_base (by omega) hx
  -- the digits of `m + 1`, once those of `m` are known
  have key : ∀ d L, d < b - 1 → (∀ x ∈ L, x < b) → (∀ h : L ≠ [], L.getLast h ≠ 0) →
      m = Nat.ofDigits b (replicate r (b - 1) ++ d :: L) →
      Nat.digits b (m + 1) = replicate r 0 ++ (d + 1) :: L := by
    intro d L hd hL hl hm
    have e : m + 1 = Nat.ofDigits b (replicate r 0 ++ (d + 1) :: L) := by
      have h9 := ofDigits_nines hb r
      rw [hm, Nat.ofDigits_append, Nat.ofDigits_append, ofDigits_zeros, List.length_replicate,
        List.length_replicate, Nat.ofDigits_cons, Nat.ofDigits_cons]
      linear_combination h9
    rw [e]
    refine Nat.digits_ofDigits b (by omega) _ ?_ ?_
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]; omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact hL x hx
    · intro h
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      by_cases hn : L = []
      · subst hn; simp
      · rw [List.getLast_cons hn]; exact hl hn
  cases hT : (Nat.digits b m).dropWhile (· = b - 1) with
  | nil =>
    rw [hT, List.append_nil] at hs
    refine ⟨0, [], by omega, Or.inr ⟨rfl, rfl, hs.symm⟩, key 0 [] (by omega) (by simp) (by simp) ?_⟩
    rw [Nat.ofDigits_append, hs, Nat.ofDigits_digits]
    simp
  | cons d L =>
    rw [hT] at hs
    have hne : d ≠ b - 1 := by
      have := List.head_dropWhile_not (· = b - 1) (l := Nat.digits b m) (by rw [hT]; simp)
      simpa [hT] using this
    have hd : d < b := hlt d (by rw [← hs]; simp)
    refine ⟨d, L, by omega, Or.inl hs.symm, key d L (by omega) (fun x hx => hlt x (by
      rw [← hs]; simp [hx])) ?_ (by rw [hs, Nat.ofDigits_digits])⟩
    intro hn
    have hm : m ≠ 0 := by rintro rfl; simp at hs
    have := Nat.getLast_digit_ne_zero b hm
    simp only [← hs] at this
    rwa [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons hn] at this

/-- Step 1. If `m` ends with exactly `r` digits `b - 1`, then `r = z(m+1)`, the places that change
are the last `r + 1`, each changed digit goes to the next one, where `0` follows `b - 1`, and the
sum loses `r (b - 1)` and wins `1`. -/
lemma one {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    nines b m = z b (m + 1) ∧ {i | digit b m i ≠ digit b (m + 1) i} = Set.Iio (nines b m + 1) ∧
    (∀ i < nines b m + 1, digit b (m + 1) i = (digit b m i + 1) % b) ∧
    s b (m + 1) + (b - 1) * nines b m = s b m + 1 := by
  obtain ⟨d, L, hd, h, h'⟩ := shape hb m
  set r := nines b m
  have dm : ∀ i, digit b m i = (replicate r (b - 1) ++ d :: L).getD i 0 := by
    intro i
    unfold digit
    rcases h with h | ⟨rfl, rfl, h⟩
    · rw [h]
    · rw [h]
      rcases lt_trichotomy i r with hi | rfl | hi
      · rw [List.getD_append _ _ _ _ (by simpa using hi)]
      · simp [List.getD_eq_getElem?_getD]
      · rw [List.getD_eq_default _ _ (by simpa using hi.le),
          List.getD_eq_default _ _ (by simp; omega)]
  have dn : ∀ i, digit b (m + 1) i = (replicate r 0 ++ (d + 1) :: L).getD i 0 := by
    intro i; unfold digit; rw [h']
  have low : ∀ i < r, digit b m i = b - 1 ∧ digit b (m + 1) i = 0 := by
    intro i hi
    rw [dm, dn, List.getD_append _ _ _ _ (by simpa using hi),
      List.getD_append _ _ _ _ (by simpa using hi)]
    simp [List.getD_eq_getElem?_getD, hi]
  have mid : digit b m r = d ∧ digit b (m + 1) r = d + 1 := by
    rw [dm, dn]
    constructor <;> rw [List.getD_append_right _ _ _ _ (by simp)] <;> simp
  have high : ∀ i, r < i → digit b m i = digit b (m + 1) i := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = r + (j + 1) := ⟨i - r - 1, by omega⟩
    rw [dm, dn, List.getD_append_right _ _ _ _ (by simp),
      List.getD_append_right _ _ _ _ (by simp)]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold z
    rw [h', List.takeWhile_append_of_pos (by simp)]
    simp
  · ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    rcases lt_trichotomy i r with hi | rfl | hi
    · rw [(low i hi).1, (low i hi).2]; omega
    · rw [mid.1, mid.2]; omega
    · simp only [high i hi, ne_eq, not_true_eq_false, false_iff]; omega
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [(low i hi).1, (low i hi).2, Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [mid.1, mid.2, Nat.mod_eq_of_lt (by omega)]
  · have sm : s b m = r * (b - 1) + (d + L.sum) := by
      unfold s
      rcases h with h | ⟨rfl, rfl, h⟩ <;> rw [h] <;> simp
    have sn : s b (m + 1) = d + 1 + L.sum := by unfold s; rw [h']; simp
    rw [sm, sn]; ring

/-- Part (a). -/
theorem step {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    changed b (n - 1) n = z b n + 1 ∧
    (s b n : ℤ) = s b (n - 1) + 1 - ((b : ℤ) - 1) * z b n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h2, -, h3⟩ := one hb m
  rw [Nat.add_sub_cancel]
  constructor
  · unfold changed
    rw [h2, h1, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  · rw [h1] at h3
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h3
    push_cast
    have : (s (c + 1) (m + 1) : ℤ) + c * z (c + 1) (m + 1) = s (c + 1) m + 1 := by exact_mod_cast h3
    linear_combination this

/-- Step 2, the sum of the equations for `s`. -/
lemma sum_s {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (s b n : ℤ) = n - ((b : ℤ) - 1) * ∑ i ∈ Finset.Icc 1 n, (z b i : ℤ) := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    have h := (step hb (n := n + 1) (by omega)).2
    rw [Nat.add_sub_cancel, ih] at h
    rw [Finset.sum_Icc_succ_top (by omega), h]
    push_cast
    ring

/-- For `n ≥ 1` the sum of the digits is at least `1`. -/
lemma s_pos (b : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ s b n := by
  have h0 : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have := Nat.getLast_digit_ne_zero b (m := n) (by omega)
  have := List.single_le_sum (l := Nat.digits b n) (by simp) _ (List.getLast_mem h0)
  unfold s
  omega

/-- logic.machines.counter-cost.proof. Parts (a) and (b). -/
theorem cost {b : ℕ} (hb : 2 ≤ b) :
    (∀ n, 1 ≤ n → changed b (n - 1) n = z b n + 1 ∧
      (s b n : ℤ) = s b (n - 1) + 1 - ((b : ℤ) - 1) * z b n) ∧
    (∀ n, ((∑ i ∈ Finset.Icc 1 n, changed b (i - 1) i : ℕ) : ℚ) =
      n + ((n : ℚ) - s b n) / (b - 1)) ∧
    ∀ n, 1 ≤ n → ((∑ i ∈ Finset.Icc 1 n, changed b (i - 1) i : ℕ) : ℚ) < b / (b - 1) * n ∧
      (b : ℚ) / (b - 1) * n ≤ 2 * n := by
  have hb' : (0 : ℚ) < (b : ℚ) - 1 := by
    have : (2 : ℚ) ≤ b := by exact_mod_cast hb
    linarith
  have all : ∀ n, ((∑ i ∈ Finset.Icc 1 n, changed b (i - 1) i : ℕ) : ℚ) =
      n + ((n : ℚ) - s b n) / (b - 1) := by
    intro n
    have h1 : ∑ i ∈ Finset.Icc 1 n, changed b (i - 1) i = ∑ i ∈ Finset.Icc 1 n, z b i + n := by
      rw [Finset.sum_congr rfl fun i hi => (step hb (Finset.mem_Icc.mp hi).1).1,
        Finset.sum_add_distrib]
      simp
    have h2 : (s b n : ℚ) = n - ((b : ℚ) - 1) * ∑ i ∈ Finset.Icc 1 n, (z b i : ℚ) := by
      exact_mod_cast sum_s hb n
    have h3 : ((n : ℚ) - s b n) / (b - 1) = ∑ i ∈ Finset.Icc 1 n, (z b i : ℚ) := by
      rw [div_eq_iff hb'.ne']; linarith
    rw [h1, h3]
    push_cast
    ring
  refine ⟨fun n => step hb, all, fun n hn => ⟨?_, ?_⟩⟩
  · have h1 : (1 : ℚ) ≤ s b n := by exact_mod_cast s_pos b hn
    have h2 : (b : ℚ) / (b - 1) * n = n + n / (b - 1) := by field_simp; ring
    rw [all, h2]
    have := div_lt_div_of_pos_right (show (n : ℚ) - s b n < n by linarith) hb'
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)
    rw [div_le_iff₀ hb']
    have : (2 : ℚ) ≤ b := by exact_mod_cast hb
    linarith

/-! ### The odometer -/

lemma digit_eq {b : ℕ} (hb : 2 ≤ b) (n i : ℕ) : digit b n i = n / b ^ i % b :=
  Nat.getD_digits n i hb

lemma changed_comm (b m n : ℕ) : changed b m n = changed b n m := by
  unfold changed; simp only [ne_comm]

/-- Step 2. `2^k - 1` has `k` digits `1`, and `2^k` one digit `1` and `k` zeros, so exactly the
last `k + 1` digits differ. -/
lemma long (k : ℕ) : changed 2 (2 ^ k - 1) (2 ^ k) = k + 1 := by
  have h1 : ∀ i, digit 2 (2 ^ k - 1) i = if i < k then 1 else 0 := by
    intro i
    have := Nat.testBit_two_pow_sub_one k i
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    rw [digit_eq le_rfl]
    split_ifs with h
    · simpa [h] using this
    · have : ¬ (2 ^ k - 1) / 2 ^ i % 2 = 1 := by simpa [h] using this
      omega
  have h2 : ∀ i, digit 2 (2 ^ k) i = if i = k then 1 else 0 := by
    intro i
    have := Nat.testBit_two_pow (n := k) (m := i)
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    rw [digit_eq le_rfl]
    split_ifs with h
    · simp [h]
    · have : ¬ 2 ^ k / 2 ^ i % 2 = 1 := by simpa [Ne.symm h] using this
      omega
  have : {i | digit 2 (2 ^ k - 1) i ≠ digit 2 (2 ^ k) i} = ↑(Finset.Iio (k + 1)) := by
    ext i
    simp only [h1, h2, Set.mem_ofPred_eq, Finset.coe_Iio, Set.mem_Iio]
    split_ifs <;> omega
  rw [changed, this, Set.ncard_coe_finset, Nat.card_Iio]

/-- To and fro between `2^k - 1` and `2^k`. -/
def walk (k j : ℕ) : ℕ := if Even j then 2 ^ k - 1 else 2 ^ k

/-- x.logic.machines.odometer.solution. (a) Six wheels suffice, each changed wheel goes to its next
digit, and there are `1111104` moves. (b) The walk to and fro changes `m (k + 1)` digits. -/
theorem odometer :
    ((∀ n ≤ 999999, ∀ i, 6 ≤ i → digit 10 n i = 0) ∧
      (∀ n i, digit 10 n i ≠ digit 10 (n + 1) i →
        digit 10 (n + 1) i = (digit 10 n i + 1) % 10) ∧
      ∑ n ∈ Finset.Icc 1 999999, changed 10 (n - 1) n = 1111104) ∧
    (∀ k, 1 ≤ k → ∀ m, 2 ≤ m → Even m → ∃ w : ℕ → ℕ,
      (∀ j < m, w (j + 1) = w j + 1 ∨ w j = w (j + 1) + 1) ∧
      ∑ j ∈ Finset.range m, changed 2 (w j) (w (j + 1)) = m * (k + 1)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro n hn i hi
    have : 10 ^ 6 ≤ 10 ^ i := Nat.pow_le_pow_right (by omega) hi
    rw [digit_eq (by omega), Nat.div_eq_of_lt (by omega)]
  · intro n i hi
    have h := one (b := 10) (by omega) n
    exact h.2.2.1 i (by
      have : i ∈ {i | digit 10 n i ≠ digit 10 (n + 1) i} := hi
      rwa [h.2.1] at this)
  · have h := (cost (b := 10) (by omega)).2.1 999999
    have h54 : s 10 999999 = 54 := by norm_num [s]
    rw [h54] at h
    have h' : ((∑ n ∈ Finset.Icc 1 999999, changed 10 (n - 1) n : ℕ) : ℚ) = (1111104 : ℕ) := by
      rw [h]; norm_num
    exact Nat.cast_injective h'
  · intro k _ m _ _
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine ⟨walk k, fun j _ => ?_, ?_⟩
    · by_cases h : Even j <;> simp only [walk, Nat.even_add_one, h, not_true_eq_false,
        not_false_eq_true, ite_true, ite_false] <;> omega
    · rw [Finset.sum_congr rfl (g := fun _ => k + 1) fun j _ => ?_]
      · simp
      · by_cases h : Even j <;> simp only [walk, Nat.even_add_one, h, not_true_eq_false,
          not_false_eq_true, ite_true, ite_false]
        · exact long k
        · rw [changed_comm]; exact long k

end Arche.Lessons.Next.N13Machines.Counter

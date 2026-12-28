import Mathlib
import Arche.Lessons.Primes.Legendre

/-! Rows of Pascal's triangle without a multiple of `p`. -/

namespace Arche.Lessons.Next.N5Primes.Rows
open Finset
open Primes.Legendre (carry position kummer)

/-- The digit of `n` at the place `i` in base `p`. -/
def digit (p n i : ℕ) : ℕ := n / p ^ i % p

variable {p : ℕ}

/-- Kummer's theorem: `p` does not divide the binomial coefficient exactly if there is no carry. -/
lemma noCarry (hp : p.Prime) (m l : ℕ) :
    ¬ p ∣ (m + l).choose m ↔ ∀ i, carry p m l (i + 1) = 0 := by
  have pos : (m + l).choose m ≠ 0 := (Nat.choose_pos (Nat.le_add_right m l)).ne'
  have bound (i : ℕ) : m + l < p ^ (m + l + i + 1) :=
    (Nat.lt_pow_self hp.one_lt).trans (Nat.pow_lt_pow_right hp.one_lt (by omega))
  have key : p ∣ (m + l).choose m ↔ ((m + l).choose m).factorization p ≠ 0 :=
    ⟨fun d => (hp.factorization_pos_of_dvd pos d).ne', fun h => Nat.dvd_of_factorization_pos h⟩
  rw [key, not_not]
  constructor
  · intro h i
    rw [kummer hp m l (m + l + (i + 1)) (bound (i + 1)), sum_eq_zero_iff] at h
    exact h i (mem_range.mpr (by omega))
  · intro h
    rw [kummer hp m l (m + l + 0) (bound 0)]
    exact sum_eq_zero fun i _ => h i

lemma carry_succ (m l i : ℕ) :
    carry p m l (i + 1) = if p ≤ digit p m i + digit p l i + carry p m l i then 1 else 0 := rfl

/-- Step 1. -/
lemma digitwise (hp : p.Prime) {m n : ℕ} (hm : m ≤ n) :
    ¬ p ∣ n.choose m ↔ ∀ i, digit p m i ≤ digit p n i := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [noCarry hp]
  -- Without a carry from the place before, the digit of the sum is the sum of the digits mod `p`.
  have add (i : ℕ) (h : carry p m l i = 0) :
      digit p (m + l) i = (digit p m i + digit p l i) % p := by
    unfold digit
    rw [position hp.pos, h, add_zero, Nat.add_mod]
  have lm (i : ℕ) : digit p m i < p := Nat.mod_lt _ hp.pos
  have ll (i : ℕ) : digit p l i < p := Nat.mod_lt _ hp.pos
  constructor
  · intro h i
    have h0 : carry p m l i = 0 := by
      cases i with
      | zero => rfl
      | succ i => exact h i
    have h1 := h i
    rw [carry_succ, h0] at h1
    have : digit p m i + digit p l i < p := by
      by_contra c
      rw [ite_eq_left (by omega)] at h1
      omega
    rw [add i h0, Nat.mod_eq_of_lt this]
    omega
  · intro h
    have all (i : ℕ) : carry p m l i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [carry_succ, ih, ite_eq_right]
        intro c
        have hi := h i
        have := lm i
        have := ll i
        rw [add i ih, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hi
        omega
    exact fun i => all (i + 1)

/-- A number below `p ^ r` is the sum of its `r` digits times the powers of `p`. -/
lemma expansion (hp : p.Prime) (r n : ℕ) (hn : n < p ^ r) :
    ∑ i : Fin r, digit p n i * p ^ (i : ℕ) = n := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have := congrArg Fin.val ((finFunctionFinEquiv (m := p) (n := r)).apply_symm_apply ⟨n, hn⟩)
  simpa [finFunctionFinEquiv, digit] using this

/-- The digits of a sum of digits times powers. -/
lemma digit_sum (hp : p.Prime) (r : ℕ) (f : Fin r → ℕ) (hf : ∀ i, f i < p) :
    (∑ i, f i * p ^ (i : ℕ)) < p ^ r ∧
      ∀ i : Fin r, digit p (∑ i, f i * p ^ (i : ℕ)) i = f i := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let g : Fin r → Fin p := fun i => ⟨f i, hf i⟩
  have e : ((finFunctionFinEquiv g : Fin (p ^ r)) : ℕ) = ∑ i, f i * p ^ (i : ℕ) := by
    simp [g]
  refine ⟨e ▸ (finFunctionFinEquiv g).2, fun i => ?_⟩
  have := congrArg (fun h : Fin r → Fin p => (h i : ℕ))
    ((finFunctionFinEquiv (m := p) (n := r)).symm_apply_apply g)
  rw [← e]
  simpa [finFunctionFinEquiv, digit, g] using this

/-- The places `m` in the row `n` whose entry is not divisible by `p`. -/
def free (p n : ℕ) : Finset ℕ := (range (n + 1)).filter fun m => ¬ p ∣ n.choose m

/-- Step 2: choose each digit freely; `r` is any number of places that suffices for `n`. -/
lemma count (hp : p.Prime) (r n : ℕ) (hn : n < p ^ r) :
    #(free p n) = ∏ i : Fin r, (digit p n i + 1) := by
  have : #(free p n) = #(Fintype.piFinset fun i : Fin r => range (digit p n i + 1)) := by
    have small (f : Fin r → ℕ) (hf : f ∈ Fintype.piFinset fun i : Fin r => range (digit p n i + 1))
        (i : Fin r) : f i ≤ digit p n i := by
      have := mem_range.mp (Fintype.mem_piFinset.mp hf i); omega
    have lt (f : Fin r → ℕ) (hf : f ∈ Fintype.piFinset fun i : Fin r => range (digit p n i + 1))
        (i : Fin r) : f i < p := (small f hf i).trans_lt (Nat.mod_lt _ hp.pos)
    refine card_nbij' (fun m i => digit p m i) (fun f => ∑ i, f i * p ^ (i : ℕ)) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [free, coe_filter, mem_range, Set.mem_ofPred_eq] at hm
      have := (digitwise hp (by omega)).mp hm.2
      simp only [Fintype.coe_piFinset, Set.mem_pi, coe_range, Set.mem_Iio]
      exact fun i _ => Nat.lt_succ_of_le (this i)
    · intro f hf
      have hf : f ∈ Fintype.piFinset fun i : Fin r => range (digit p n i + 1) := mem_coe.mp hf
      have le : ∑ i, f i * p ^ (i : ℕ) ≤ n := by
        conv_rhs => rw [← expansion hp r n hn]
        exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (small f hf i)
      obtain ⟨b, d⟩ := digit_sum hp r f (lt f hf)
      simp only [free, coe_filter, mem_range, Set.mem_ofPred_eq]
      refine ⟨by omega, (digitwise hp le).mpr fun i => ?_⟩
      by_cases hi : i < r
      · exact (d ⟨i, hi⟩).trans_le (small f hf ⟨i, hi⟩)
      · have : p ^ r ≤ p ^ i := Nat.pow_le_pow_right hp.pos (by omega)
        simp [digit, Nat.div_eq_of_lt (b.trans_le this)]
    · intro m hm
      simp only [free, coe_filter, mem_range, Set.mem_ofPred_eq] at hm
      exact expansion hp r m (by omega)
    · intro f hf
      funext i
      exact (digit_sum hp r f (lt f (mem_coe.mp hf))).2 i
  rw [this, Fintype.card_piFinset]
  simp

/-- Step 2 with the list of digits. -/
lemma countDigits (hp : p.Prime) (n : ℕ) :
    #(free p n) = ((p.digits n).map (· + 1)).prod := by
  rw [count hp (p.digits n).length n (Nat.lt_base_pow_length_digits hp.one_lt)]
  rw [← Fin.prod_univ_getElem]
  refine Fintype.prod_equiv (finCongr (by simp)) _ _ fun i => ?_
  have := Nat.getD_digits n i hp.two_le
  rw [List.getD_eq_getElem _ _ i.2] at this
  simp [digit, this]

/-- If the last `r` digits are `p - 1`, they form the number `p ^ r - 1`. -/
lemma nines (hp : p.Prime) (n r : ℕ) (h : ∀ i < r, digit p n i = p - 1) :
    n % p ^ r + 1 = p ^ r := by
  induction r with
  | zero => simp [Nat.mod_one]
  | succ r ih =>
    have e := h r (by omega)
    unfold digit at e
    rw [Nat.mod_pow_succ, e]
    have := ih fun i hi => h i (by omega)
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have : p ^ r * (p - 1) + p ^ r = p ^ (r + 1) := by
      rw [pow_succ, hq, Nat.add_sub_cancel]; ring
    omega

/-- Step 3. -/
lemma none (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (∀ m ≤ n, ¬ p ∣ n.choose m) ↔ ∃ a k, 1 ≤ a ∧ a ≤ p - 1 ∧ n = a * p ^ k - 1 := by
  have p2 := hp.two_le
  constructor
  · intro h
    let r := Nat.log p n
    have lead : p ^ r ≤ n := Nat.pow_log_le_self p (by omega)
    have top : n < p ^ (r + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
    have last (i : ℕ) (hi : i < r) : digit p n i = p - 1 := by
      by_contra ne
      have lt : digit p n i < p := Nat.mod_lt _ hp.pos
      have mn : (digit p n i + 1) * p ^ i ≤ n := by
        calc _ ≤ p * p ^ i := Nat.mul_le_mul_right _ (by omega)
          _ = p ^ (i + 1) := by ring
          _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hi
          _ ≤ n := lead
      have := (digitwise hp mn).mp (h _ mn) i
      have e : digit p ((digit p n i + 1) * p ^ i) i = digit p n i + 1 := by
        rw [digit, Nat.mul_div_cancel _ (pow_pos hp.pos i), Nat.mod_eq_of_lt (by omega)]
      omega
    have e : n + 1 = (n / p ^ r + 1) * p ^ r := by
      have := nines hp n r last
      have := Nat.div_add_mod n (p ^ r)
      rw [add_mul, one_mul, mul_comm]
      omega
    have a : n / p ^ r < p := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at top)
    by_cases c : n / p ^ r + 1 = p
    · refine ⟨1, r + 1, le_rfl, by omega, ?_⟩
      rw [c] at e
      rw [one_mul, pow_succ']
      omega
    · exact ⟨n / p ^ r + 1, r, Nat.succ_pos _, by omega, by omega⟩
  · rintro ⟨a, k, a1, ap, e⟩ m hm
    have pk : 0 < p ^ k := pow_pos hp.pos k
    have e' : n + 1 = a * p ^ k := by
      have := Nat.mul_pos a1 pk; omega
    refine (digitwise hp hm).mpr fun i => ?_
    rcases lt_or_ge i k with hi | hi
    · -- the last `k` digits of `n` are `p - 1`
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
      have pj := pow_pos hp.pos j
      have pi := pow_pos hp.pos i
      obtain ⟨c, hc⟩ : ∃ c, a * p ^ j = c + 1 := ⟨a * p ^ j - 1, by have := Nat.mul_pos a1 pj; omega⟩
      have e2 : n + 1 = ((c * p + (p - 1)) + 1) * p ^ i := by
        rw [show c * p + (p - 1) + 1 = (c + 1) * p by rw [add_mul]; omega, ← hc, e']
        ring
      have q : n / p ^ i = c * p + (p - 1) :=
        Nat.div_eq_of_lt_le (by rw [add_mul] at e2; omega) (by omega)
      have : digit p n i = p - 1 := by
        rw [digit, q, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have : digit p m i < p := Nat.mod_lt _ hp.pos
      omega
    · -- before them stands at most the digit `a - 1`
      have q : n / p ^ i < p := by
        refine Nat.div_lt_of_lt_mul ?_
        calc n < a * p ^ k := by omega
          _ ≤ p * p ^ i := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp.pos hi)
          _ = p ^ i * p := mul_comm _ _
      have le : m / p ^ i ≤ n / p ^ i := Nat.div_le_div_right hm
      rw [digit, digit, Nat.mod_eq_of_lt q, Nat.mod_eq_of_lt (le.trans_lt q)]
      exact le

/-- Step 4. -/
lemma inner (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    (∀ m, 0 < m → m < n → p ∣ n.choose m) ↔ ∃ k, n = p ^ k := by
  have ends : {0, n} ⊆ free p n := by
    intro m hm
    have := hp.one_lt.ne'
    rcases mem_insert.mp hm with rfl | hm
    · simp [free, this]
    · simp [free, mem_singleton.mp hm, this]
  have two : #({0, n} : Finset ℕ) = 2 := card_pair (by omega)
  -- The condition is that the product is `2`.
  have cond : (∀ m, 0 < m → m < n → p ∣ n.choose m) ↔ #(free p n) = 2 := by
    constructor
    · intro h
      rw [← two]
      refine congrArg card (Subset.antisymm (fun m hm => ?_) ends)
      simp only [free, mem_filter, mem_range] at hm
      by_contra c
      simp only [mem_insert, mem_singleton, not_or] at c
      exact hm.2 (h m (by omega) (by omega))
    · intro h m m0 mn
      by_contra c
      have : m ∈ free p n := by simp only [free, mem_filter, mem_range]; exact ⟨by omega, c⟩
      rw [← eq_of_subset_of_card_le ends (by omega)] at this
      simp only [mem_insert, mem_singleton] at this
      omega
  have big : n < p ^ n := Nat.lt_pow_self hp.one_lt
  rw [cond, count hp n n big]
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := exists_ne_one_of_prod_ne_one (h.trans_ne (by norm_num))
    have dj : digit p n j + 1 = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp (h ▸ dvd_prod_of_mem _ (mem_univ j)) |>.resolve_left hj
    rw [← mul_prod_erase _ _ (mem_univ j), dj] at h
    have rest (i : Fin n) (hi : i ≠ j) : digit p n i = 0 := by
      have := dvd_prod_of_mem (fun i : Fin n => digit p n i + 1) (mem_erase.mpr ⟨hi, mem_univ i⟩)
      rw [show ∏ i ∈ univ.erase j, (digit p n i + 1) = 1 by omega, Nat.dvd_one] at this
      omega
    refine ⟨j, ?_⟩
    conv_lhs => rw [← expansion hp n n big]
    rw [sum_eq_single j (fun i _ hi => by rw [rest i hi, zero_mul]) (by simp),
      show digit p n j = 1 by omega, one_mul]
  · rintro ⟨k, e⟩
    have hk : k < n := e ▸ Nat.lt_pow_self hp.one_lt
    have one : digit p n k = 1 := by
      rw [digit, e, Nat.div_self (pow_pos hp.pos k), Nat.mod_eq_of_lt hp.one_lt]
    have zero (i : ℕ) (hi : i ≠ k) : digit p n i = 0 := by
      rw [digit, e]
      rcases lt_or_gt_of_ne hi with hi | hi
      · rw [Nat.pow_div hi.le hp.pos]
        exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
      · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right hp.one_lt hi), Nat.zero_mod]
    rw [prod_eq_single (⟨k, hk⟩ : Fin n) (fun i _ hi => by
      rw [zero i fun c => hi (Fin.ext c), zero_add]) (by simp)]
    simp [one]

/-- x.nt.spread.row.solution, with the remark on `p = 2`. In (b) the case `a = 1`, `k = 0` does not
occur. -/
theorem rows (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    #((range (n + 1)).filter fun m => ¬ p ∣ n.choose m) = ((p.digits n).map (· + 1)).prod ∧
    ((∀ m ≤ n, ¬ p ∣ n.choose m) ↔ ∃ a k, 1 ≤ a ∧ a ≤ p - 1 ∧ n = a * p ^ k - 1) ∧
    (∀ a k, n = a * p ^ k - 1 → ¬ (a = 1 ∧ k = 0)) ∧
    ((∀ m, 0 < m → m < n → p ∣ n.choose m) ↔ ∃ k, n = p ^ k) ∧
    ((∀ m ≤ n, Odd (n.choose m)) ↔ ∃ k, n = 2 ^ k - 1) := by
  refine ⟨countDigits hp n, none hp hn, ?_, inner hp hn, ?_⟩
  · rintro a k e ⟨rfl, rfl⟩
    simp at e
    omega
  · have := none Nat.prime_two hn
    simp only [← even_iff_two_dvd, Nat.not_even_iff_odd] at this
    rw [this]
    constructor
    · rintro ⟨a, k, h1, h2, e⟩
      obtain rfl : a = 1 := by omega
      exact ⟨k, by simpa using e⟩
    · rintro ⟨k, e⟩
      exact ⟨1, k, le_rfl, by norm_num, by simpa using e⟩

end Arche.Lessons.Next.N5Primes.Rows

import Arche.Lessons.First.W1Numbers.Reals

/-! Certificates for `set.numbers.false-nines.witness` and `x.set.numbers.two-decimals.solution`. -/

namespace Arche.Lessons.First.W1Numbers.Decimals

/-! ### Zero point nine nine nine and so on

Here a real number is a class of Cauchy sequences, as in `set.numbers.reals`. -/

section Nines

open Reals

/-- The sequence `0.9, 0.99, 0.999, …`. The member with index `n` has `n + 1` nines. -/
def nines (n : ℕ) : ℚ := ∑ i ∈ Finset.range (n + 1), 9 / 10 ^ (i + 1)

theorem nines_eq (n : ℕ) : nines n = 1 - 1 / 10 ^ (n + 1) := by
  induction n with
  | zero => norm_num [nines]
  | succ n ih =>
    have h1 : nines (n + 1) = nines n + 9 / 10 ^ (n + 1 + 1) := Finset.sum_range_succ _ _
    rw [h1, ih, pow_succ (10 : ℚ) (n + 1)]
    field_simp
    ring

/-- No member reaches `1`. -/
theorem nines_lt (n : ℕ) : nines n < 1 := by
  rw [nines_eq]
  have : (0 : ℚ) < 1 / 10 ^ (n + 1) := by positivity
  linarith

/-- The differences form a null sequence, because `10 ^ n ≥ n` and some natural number is larger
than `1 / ε`. -/
theorem remainder_null : IsNull fun n => 1 - nines n := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (N : ℚ) ≤ 10 ^ (n + 1) := by
    have h2 : n + 1 < 10 ^ (n + 1) := Nat.lt_pow_self (by norm_num)
    exact_mod_cast (by omega : N ≤ 10 ^ (n + 1))
  have e : 1 - nines n = 1 / 10 ^ (n + 1) := by rw [nines_eq]; ring
  change |1 - nines n| < ε
  rw [e, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

theorem nines_cauchy : IsCauchy nines := by
  intro ε hε
  obtain ⟨N, hN⟩ := remainder_null _ (half_pos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := abs_lt.1 (hN m hm)
  have h2 := abs_lt.1 (hN n hn)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The number `0.999…`. -/
def zeroPointNines : R := cls nines nines_cauchy

theorem zeroPointNines_eq : zeroPointNines = 1 :=
  ((cls_eq_iff (cauchy_const 1) nines_cauchy).2 remainder_null).symm

/-- What does follow from "every member is less than `1`". -/
theorem class_le_one (x : ℕ → ℚ) (hx : IsCauchy x) (h : ∀ n, x n < 1) : cls x hx ≤ 1 := by
  refine not_lt.1 ?_
  rintro ⟨δ, hδ, N, hN⟩
  have h1 := hN N le_rfl
  have h2 := h N
  simp only at h1
  linarith

/-- **set.numbers.false-nines.witness.** The members of the sequence are `1 - 10 ^ (-n)`, and each is
less than `1`, as rational and as real numbers. The differences form a null sequence, so the class
`0.999…` equals `1` and is not less than `1`. The rule used in the claim, from "every member is less
than `1`" to "the class is less than `1`", is false; what follows is `≤`. -/
theorem nines_refuted :
    (∀ n, nines n = 1 - 1 / 10 ^ (n + 1)) ∧ (∀ n, nines n < 1) ∧ (∀ n, ι (nines n) < 1) ∧
    (IsNull fun n => 1 - nines n) ∧
    zeroPointNines = 1 ∧ ¬ zeroPointNines < 1 ∧
    ¬ (∀ x hx, (∀ n, x n < 1) → cls x hx < 1) ∧
    ∀ x hx, (∀ n, x n < 1) → cls x hx ≤ 1 := by
  have h : ¬ zeroPointNines < 1 := by rw [zeroPointNines_eq]; exact lt_irrefl _
  exact ⟨nines_eq, nines_lt, fun n => by simpa using ι_lt.2 (nines_lt n), remainder_null,
    zeroPointNines_eq, h, fun k => h (k nines nines_cauchy nines_lt), class_le_one⟩

end Nines

/-! ### Two decimal expansions

Here `ℝ` is Mathlib's field of real numbers. The digit `d_{i+1}` of the text is `d i`. -/

/-- The sum of the first `n` terms, `d₁ / 10 + ⋯ + dₙ / 10 ^ n`. -/
noncomputable def part (d : ℕ → Fin 10) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((d i : ℕ) : ℝ) / 10 ^ (i + 1)

/-- The number `0.d₁d₂d₃…`, the least upper bound of the sums with `n ≥ 1` terms. -/
noncomputable def value (d : ℕ → Fin 10) : ℝ := ⨆ n : ℕ, part d (n + 1)

/-- The unit of the place `n`. -/
noncomputable def u (n : ℕ) : ℝ := 1 / 10 ^ n

theorem u_pos (n : ℕ) : 0 < u n := by unfold u; positivity

theorem u_succ (n : ℕ) : u n = 10 * u (n + 1) := by
  unfold u; rw [pow_succ]; field_simp

theorem part_succ (d : ℕ → Fin 10) (n : ℕ) :
    part d (n + 1) = part d n + ((d n : ℕ) : ℝ) * u (n + 1) := by
  rw [part, Finset.sum_range_succ, ← part, u, mul_one_div]

theorem digit_le (a : Fin 10) : ((a : ℕ) : ℝ) ≤ 9 := by
  exact_mod_cast (by omega : (a : ℕ) ≤ 9)

/-- `u n` is smaller than every positive number from some place on. -/
theorem u_small {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, u n < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (N : ℝ) ≤ 10 ^ n := by
    have h2 : n < 10 ^ n := Nat.lt_pow_self (by norm_num)
    exact_mod_cast (by omega : N ≤ 10 ^ n)
  rw [u, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

theorem part_mono (d : ℕ → Fin 10) : Monotone (part d) :=
  monotone_nat_of_le_succ fun n => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (d n : ℕ)) (u_pos (n + 1)).le
    rw [part_succ]; linarith

/-- With nines in all places the terms after the place `k` add up to `10 ^ (-k) - 10 ^ (-n)`; other
digits give at most that. -/
theorem tail_le (d : ℕ → Fin 10) {k n : ℕ} (h : k ≤ n) : part d n - part d k ≤ u k - u n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have h1 := mul_le_mul_of_nonneg_right (digit_le (d n)) (u_pos (n + 1)).le
    have h2 := u_succ n
    rw [part_succ]; linarith

theorem part_isLUB (d : ℕ → Fin 10) : IsLUB (Set.range fun n => part d (n + 1)) (value d) := by
  refine isLUB_ciSup ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 := tail_le d (Nat.zero_le (n + 1))
  have h2 := u_pos (n + 1)
  have h3 : part d 0 = 0 := by simp [part]
  have h4 : u 0 = 1 := by simp [u]
  simp only
  linarith

theorem part_le_value (d : ℕ → Fin 10) (n : ℕ) : part d n ≤ value d :=
  (part_mono d n.le_succ).trans ((part_isLUB d).1 ⟨n, rfl⟩)

/-- A bound for the sums from some place on is a bound for the value. -/
theorem value_le {d : ℕ → Fin 10} {k : ℕ} {b : ℝ} (h : ∀ n ≥ k, part d n ≤ b) : value d ≤ b := by
  refine (part_isLUB d).2 ?_
  rintro _ ⟨n, rfl⟩
  exact (part_mono d (le_max_left (n + 1) k)).trans (h _ (le_max_right _ _))

/-! Step 1: finding the digits. -/

/-- **x.set.numbers.two-decimals.solution, step 1**, which is part (a). -/
theorem exists_expansion (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : ∃ d, x = value d := by
  -- `m n` is the largest integer that is at most `10 ^ n x`
  let m : ℕ → ℤ := fun n => ⌊10 ^ n * x⌋
  have m0 : m 0 = 0 := Int.floor_eq_zero_iff.2 ⟨by simpa using h0, by simpa using h1⟩
  have lo : ∀ n, (m n : ℝ) ≤ 10 ^ n * x := fun n => Int.floor_le _
  have hi : ∀ n, 10 ^ n * x < m n + 1 := fun n => Int.lt_floor_add_one _
  have step : ∀ n, 0 ≤ m (n + 1) - 10 * m n ∧ m (n + 1) - 10 * m n < 10 := by
    intro n
    have e : (10 : ℝ) ^ (n + 1) * x = 10 * (10 ^ n * x) := by ring
    have a1 := lo n
    have a2 := hi n
    have b1 := lo (n + 1)
    have b2 := hi (n + 1)
    rw [e] at b1 b2
    have c1 : (10 * m n : ℝ) < m (n + 1) + 1 := by linarith
    have c2 : (m (n + 1) : ℝ) < 10 * m n + 10 := by linarith
    have c1' : 10 * m n < m (n + 1) + 1 := by exact_mod_cast c1
    have c2' : m (n + 1) < 10 * m n + 10 := by exact_mod_cast c2
    omega
  let d : ℕ → Fin 10 := fun n =>
    ⟨(m (n + 1) - 10 * m n).toNat, by have := step n; omega⟩
  have hd : ∀ n, ((d n : ℕ) : ℝ) = m (n + 1) - 10 * m n := by
    intro n
    have h2 : (((m (n + 1) - 10 * m n).toNat : ℕ) : ℤ) = m (n + 1) - 10 * m n :=
      Int.toNat_of_nonneg (step n).1
    exact_mod_cast congrArg (Int.cast (R := ℝ)) h2
  have hp : ∀ n, part d n = m n * u n := by
    intro n
    induction n with
    | zero => simp [part, m0]
    | succ n ih => rw [part_succ, ih, hd, u_succ n]; ring
  have eu : ∀ n, x = 10 ^ n * x * u n := fun n => by unfold u; field_simp
  have below : ∀ n, part d n ≤ x := fun n => by
    have h2 := mul_le_mul_of_nonneg_right (lo n) (u_pos n).le
    rw [← eu n] at h2; rw [hp]; exact h2
  have near : ∀ n, x < part d n + u n := fun n => by
    have h2 := mul_lt_mul_of_pos_right (hi n) (u_pos n)
    rw [← eu n] at h2; rw [hp]; linarith
  -- so no smaller upper bound than `x` is possible
  refine ⟨d, le_antisymm ?_ (value_le (k := 0) fun n _ => below n)⟩
  by_contra h
  obtain ⟨N, hN⟩ := u_small (sub_pos.2 (not_le.1 h))
  have h2 := hN N le_rfl
  have h3 := near N
  have h4 := part_le_value d N
  linarith

/-! Step 2: what the tail can add. The remainder `t_k` of the text is `value d - part d k`. -/

theorem rem_nonneg (d : ℕ → Fin 10) (k : ℕ) : 0 ≤ value d - part d k :=
  sub_nonneg.2 (part_le_value d k)

theorem rem_le (d : ℕ → Fin 10) (k : ℕ) : value d - part d k ≤ u k := by
  have h : value d ≤ part d k + u k := value_le (k := k) fun n hn => by
    have h1 := tail_le d hn
    have h2 := u_pos n
    linarith
  linarith

/-- The remainder is `0` exactly when all later digits are `0`. -/
theorem rem_eq_zero_iff (d : ℕ → Fin 10) (k : ℕ) :
    value d - part d k = 0 ↔ ∀ i ≥ k, d i = 0 := by
  constructor
  · intro h i hi
    by_contra hne
    have h1 : (1 : ℝ) ≤ ((d i : ℕ) : ℝ) := by
      have h2 : (d i : ℕ) ≠ 0 := fun h3 => hne (Fin.ext h3)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h2
    have h3 := mul_le_mul_of_nonneg_right h1 (u_pos (i + 1)).le
    have h4 := part_le_value d (i + 1)
    have h5 := part_mono d hi
    have h6 := u_pos (i + 1)
    rw [part_succ] at h4
    linarith
  · intro h
    have h1 : ∀ n ≥ k, part d n = part d k := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => rw [part_succ, ih, h n hn]; simp
    have h2 : value d ≤ part d k := value_le fun n hn => (h1 n hn).le
    have h3 := part_le_value d k
    linarith

/-- The remainder is `10 ^ (-k)` exactly when all later digits are `9`. -/
theorem rem_eq_unit_iff (d : ℕ → Fin 10) (k : ℕ) :
    value d - part d k = u k ↔ ∀ i ≥ k, d i = 9 := by
  constructor
  · intro h i hi
    by_contra hne
    have h1 : ((d i : ℕ) : ℝ) ≤ 8 := by
      have h2 : (d i : ℕ) ≠ 9 := fun h3 => hne (Fin.ext h3)
      exact_mod_cast (by omega : (d i : ℕ) ≤ 8)
    have h3 := mul_le_mul_of_nonneg_right h1 (u_pos (i + 1)).le
    have h4 : value d ≤ part d k + u k - u (i + 1) := value_le (k := i + 1) fun n hn => by
      have a1 := tail_le d hi
      have a2 := tail_le d hn
      have a3 := u_pos n
      have a4 := u_succ i
      rw [part_succ] at a2
      linarith
    have h5 := u_pos (i + 1)
    linarith
  · intro h
    have h1 : ∀ n ≥ k, part d n - part d k = u k - u n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        have h2 : ((d n : ℕ) : ℝ) = 9 := by rw [h n hn]; norm_num
        have h3 := u_succ n
        rw [part_succ, h2]; linarith
    refine le_antisymm (rem_le d k) ?_
    by_contra hlt
    obtain ⟨N, hN⟩ := u_small (sub_pos.2 (not_le.1 hlt))
    have h2 := hN (max N k) (le_max_left _ _)
    have h3 := h1 (max N k) (le_max_right _ _)
    have h4 := part_le_value d (max N k)
    linarith

/-! Step 3: two sequences with one value. -/

/-- **x.set.numbers.two-decimals.solution, step 3**, which is part (b). -/
theorem equal_iff (d e : ℕ → Fin 10) (k : ℕ) (same : ∀ i < k, d i = e i) (less : d k < e k) :
    value d = value e ↔ (e k : ℕ) = (d k : ℕ) + 1 ∧ (∀ i > k, d i = 9) ∧ ∀ i > k, e i = 0 := by
  have hp : part d k = part e k :=
    Finset.sum_congr rfl fun i hi => by rw [same i (Finset.mem_range.1 hi)]
  have hd := part_succ d k
  have he := part_succ e k
  have hu := u_pos (k + 1)
  have t := rem_le d (k + 1)
  have v := rem_nonneg e (k + 1)
  have hle : (d k : ℕ) + 1 ≤ (e k : ℕ) := less
  have nines := rem_eq_unit_iff d (k + 1)
  have zeros := rem_eq_zero_iff e (k + 1)
  constructor
  · intro h
    have h1 : (((d k : ℕ) : ℝ) + 1) ≤ ((e k : ℕ) : ℝ) := by exact_mod_cast hle
    have h2 := mul_le_mul_of_nonneg_right h1 hu.le
    -- `(e_k - d_k) 10 ^ (-k) = t_k - u_k`, at least one unit on the left, at most one on the right
    have h3 : ((e k : ℕ) : ℝ) * u (k + 1) = (((d k : ℕ) : ℝ) + 1) * u (k + 1) := by linarith
    have h4 : ((e k : ℕ) : ℝ) = ((d k : ℕ) : ℝ) + 1 := mul_right_cancel₀ hu.ne' h3
    exact ⟨by exact_mod_cast h4, nines.1 (by linarith), zeros.1 (by linarith)⟩
  · rintro ⟨h1, h2, h3⟩
    have a := nines.2 h2
    have b := zeros.2 h3
    have c : ((e k : ℕ) : ℝ) = ((d k : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    rw [c] at he
    linarith

/-- Only numbers with a finite expansion have two: of two different expansions of one number one
ends in zeros, and the other one in nines. -/
theorem one_is_finite (d e : ℕ → Fin 10) (h : d ≠ e) (hv : value d = value e) :
    ∃ k, ((∀ i > k, d i = 9) ∧ ∀ i > k, e i = 0) ∨ ((∀ i > k, e i = 9) ∧ ∀ i > k, d i = 0) := by
  classical
  have hex : ∃ i, d i ≠ e i := Function.ne_iff.1 h
  have same : ∀ i < Nat.find hex, d i = e i := fun i hi => not_not.1 (Nat.find_min hex hi)
  refine ⟨Nat.find hex, ?_⟩
  rcases lt_or_gt_of_ne (Nat.find_spec hex) with l | l
  · exact Or.inl ((equal_iff d e _ same l).1 hv).2
  · exact Or.inr ((equal_iff e d _ (fun i hi => (same i hi).symm) l).1 hv.symm).2

/-- **x.set.numbers.two-decimals.solution.** Parts (a) and (b), and the answer. The value is the
least upper bound of the sums with at least one term. -/
theorem two_decimals :
    (∀ d, IsLUB (Set.range fun n => part d (n + 1)) (value d)) ∧
    -- (a)
    (∀ x : ℝ, 0 ≤ x → x < 1 → ∃ d, x = value d) ∧
    -- (b)
    (∀ (d e : ℕ → Fin 10) (k : ℕ), (∀ i < k, d i = e i) → d k < e k →
      (value d = value e ↔
        (e k : ℕ) = (d k : ℕ) + 1 ∧ (∀ i > k, d i = 9) ∧ ∀ i > k, e i = 0)) ∧
    -- the answer
    ∀ d e : ℕ → Fin 10, d ≠ e → value d = value e →
      ∃ k, ((∀ i > k, d i = 9) ∧ ∀ i > k, e i = 0) ∨ ((∀ i > k, e i = 9) ∧ ∀ i > k, d i = 0) :=
  ⟨part_isLUB, exists_expansion, equal_iff, one_is_finite⟩

end Arche.Lessons.First.W1Numbers.Decimals

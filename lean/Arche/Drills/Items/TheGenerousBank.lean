import Arche.Developments.TheGenerousBank.Claim1
import Arche.Developments.TheGenerousBank.Claim2
import Arche.Developments.TheGenerousBank.Claim3
import Arche.Drills.Items.OverTheEdge
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.ana.series.e.the-generous-bank`. The number `e` is
`Real.exp 1`. The partial sums `1 + 1/1! + … + 1/m!` are the `s m` of the claim `m2` of the
reading. The terms of a sum without end are `a 1, a 2, a 3, …`, and `ValueIs a v` says, as in the
drills `OverTheEdge`, that its partial sums converge to `v`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.TheGenerousBank

open Filter Topology Finset
open Arche.Developments.TheGenerousBank
open Arche.Developments.TheGenerousBank.Claim2 (s)
open Arche.Drills.Items.OverTheEdge (ValueIs value_unique)

/-- Among all lists of `n` positive numbers with the sum `T`, the largest product is `(T/n)^n`. -/
theorem greatest {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) :
    IsGreatest {p : ℝ | ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = T ∧ ∏ i, a i = p}
      ((T / n) ^ n) := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨fun _ => T / n, fun _ => by positivity, ?_, by simp [div_pow]⟩, ?_⟩
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rintro _ ⟨a, ha, rfl, rfl⟩
    exact (Claim1.means hn a ha).1

/-- For `n` positive numbers with a fixed sum the product is largest exactly if they are all equal. For
ten positive numbers with the sum 20 the largest product is 1024, for three with the sum 12 it
is 64. -/
theorem largest_product :
    (∀ (n : ℕ) (T : ℝ) (a : Fin n → ℝ), 1 ≤ n → (∀ i, 0 < a i) → ∑ i, a i = T →
      ∏ i, a i ≤ (T / n) ^ n ∧ (∏ i, a i = (T / n) ^ n ↔ ∀ i, a i = T / n)) ∧
    IsGreatest {p : ℝ | ∃ a : Fin 10 → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 20 ∧ ∏ i, a i = p} 1024 ∧
    IsGreatest {p : ℝ | ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 12 ∧ ∏ i, a i = p} 64 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro n _ a hn ha rfl
    exact Claim1.means hn a ha
  · have h := greatest (n := 10) (by norm_num) (T := 20) (by norm_num)
    norm_num at h ⊢
    exact h
  · have h := greatest (n := 3) (by norm_num) (T := 12) (by norm_num)
    norm_num at h ⊢
    exact h

theorem x_lt_e {n : ℕ} (hn : 1 ≤ n) : (1 + 1 / (n : ℝ)) ^ n < Real.exp 1 :=
  (Claim1.x_rises hn).trans_le (ge_of_tendsto Claim1.x_tendsto
    ((eventually_ge_atTop (n + 1)).mono fun _ hm => Claim1.x_le (by omega) hm))

theorem e_lt_y {n : ℕ} (hn : 1 ≤ n) : Real.exp 1 < (1 + 1 / (n : ℝ)) ^ (n + 1) :=
  (le_of_tendsto Claim1.y_tendsto
    ((eventually_ge_atTop (n + 1)).mono fun _ hm => Claim1.y_le (by omega) hm)).trans_lt
    (Claim1.y_falls hn)

/-- `x_lt_e` for a power that is written out. -/
theorem not_e_lt (n : ℕ) {m : ℕ} {a : ℝ} (hn : 1 ≤ n) (ha : a = 1 + 1 / (n : ℝ)) (hm : m = n) :
    ¬ Real.exp 1 < a ^ m := by
  subst ha hm
  exact not_lt.2 (x_lt_e hn).le

/-- `e_lt_y` for a power that is written out. It is stated with a double negation, because Lean
would otherwise multiply the power out. -/
theorem e_lt (n : ℕ) {m : ℕ} {a : ℝ} (hn : 1 ≤ n) (ha : a = 1 + 1 / (n : ℝ)) (hm : m = n + 1) :
    ¬ ¬ Real.exp 1 < a ^ m := by
  subst ha hm
  exact not_not.2 (e_lt_y hn)

/-- The second and the fourth number are larger than `e`, the first and the third are smaller. The
powers `(1 + 1/n)^n` rise to `e` and stay smaller, the powers `(1 + 1/n)^(n + 1)` fall to `e` and
stay larger, and `100/99 = 1 + 1/99`. -/
theorem larger_than_e :
    (¬ Real.exp 1 < (1 + 1 / 1000) ^ 1000 ∧ Real.exp 1 < (1 + 1 / 1000) ^ 1001 ∧
      ¬ Real.exp 1 < (101 / 100) ^ 100 ∧ Real.exp 1 < (100 / 99) ^ 100) ∧
    (∀ n : ℕ, 1 ≤ n → (1 + 1 / (n : ℝ)) ^ n < (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ∧
      (1 + 1 / (n : ℝ)) ^ n < Real.exp 1) ∧
    Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 1)) ∧
    (∀ n : ℕ, 1 ≤ n → (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1 + 1) < (1 + 1 / (n : ℝ)) ^ (n + 1) ∧
      Real.exp 1 < (1 + 1 / (n : ℝ)) ^ (n + 1)) ∧
    Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ (n + 1)) atTop (𝓝 (Real.exp 1)) ∧
    (101 / 100 : ℝ) = 1 + 1 / 100 ∧ (100 / 99 : ℝ) = 1 + 1 / 99 := by
  have third : (101 / 100 : ℝ) = 1 + 1 / 100 := by norm_num
  have fourth : (100 / 99 : ℝ) = 1 + 1 / 99 := by norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun n hn => ⟨Claim1.x_rises hn, x_lt_e hn⟩, Claim1.x_tendsto,
    fun n hn => ⟨Claim1.y_falls hn, e_lt_y hn⟩, Claim1.y_tendsto, third, fourth⟩
  · exact not_e_lt 1000 (by norm_num) (by norm_num) (by norm_num)
  · by_contra h
    exact e_lt 1000 (by norm_num) (by norm_num) (by norm_num) h
  · exact not_e_lt 100 (by norm_num) (by norm_num) (by norm_num)
  · by_contra h
    exact e_lt 99 (by norm_num) (by norm_num) (by norm_num) h

/-- If a sequence goes to `1/c`, then `1/N` is its limit only for `N = c`. -/
theorem limit_iff {f : ℕ → ℝ} {c : ℝ} (h : Tendsto f atTop (𝓝 (1 / c))) (N : ℝ) :
    Tendsto f atTop (𝓝 (1 / N)) ↔ N = c := by
  constructor
  · intro h'
    have := tendsto_nhds_unique h' h
    rwa [one_div, one_div, inv_inj] at this
  · rintro rfl
    exact h

/-- The first expression goes to `1/N` exactly for `N = 24`, the second exactly for `N = 8`. The two
ways of writing them in the explanation are right. -/
theorem limit_of_a_heap :
    (∀ N : ℝ, Tendsto (fun n : ℕ => (n.choose 4 : ℝ) * (1 / (n : ℝ) ^ 4)) atTop (𝓝 (1 / N)) ↔
      N = 24) ∧
    (∀ N : ℝ, Tendsto (fun n : ℕ => (n.choose 2 : ℝ) * (1 / (2 * (n : ℝ)) ^ 2)) atTop
      (𝓝 (1 / N)) ↔ N = 8) ∧
    (∀ n : ℕ, (n.choose 4 : ℝ) = n * (n - 1) * (n - 2) * (n - 3) / 24) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (n - 1) * (n - 2) * (n - 3) / n ^ 4) atTop (𝓝 1) ∧
    (∀ n : ℕ, (n.choose 2 : ℝ) * (1 / (2 * (n : ℝ)) ^ 2) = n * (n - 1) / (2 * (4 * n ^ 2))) := by
  have h4 := Claim2.heap_tendsto 4
  have h2 := Claim2.heap_tendsto 2
  unfold Claim2.heap at h4 h2
  norm_num [Nat.factorial] at h4 h2
  have c4 (n : ℕ) : (n.choose 4 : ℝ) = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
    rw [Nat.cast_choose_eq_descPochhammer_div]
    simp [descPochhammer_succ_right, Nat.factorial]
  refine ⟨limit_iff ?_, limit_iff ?_, c4, ?_, fun n => ?_⟩
  · simpa using h4
  · have := h2.mul_const (1 / 4)
    norm_num at this ⊢
    refine this.congr fun n => ?_
    ring
  · have := h4.mul_const 24
    norm_num at this
    refine this.congr fun n => ?_
    rw [c4]
    ring
  · rw [Nat.cast_choose_two]
    ring

/-- The setting of the drill: `a n k` is at least 0 for `k = 1, …, n`, and goes to 0 if `k` stays
the same and `n` grows. -/
def Setting (a : ℕ → ℕ → ℝ) : Prop :=
  (∀ n, ∀ k ∈ Icc 1 n, 0 ≤ a n k) ∧ ∀ k ≥ 1, Tendsto (fun n => a n k) atTop (𝓝 0)

/-- The condition `C` on the numbers `a n k` is enough for `a n 1 + … + a n n` to go to 0. -/
def Enough (C : (ℕ → ℕ → ℝ) → Prop) : Prop :=
  ∀ a, Setting a → C a → Tendsto (fun n => ∑ k ∈ Icc 1 n, a n k) atTop (𝓝 0)

theorem geometric_tail (m n : ℕ) : ∑ k ∈ Ioc m n, (1 / 2 ^ k : ℝ) ≤ 1 / 2 ^ m := by
  rcases le_total n m with h | h
  · rw [Ioc_eq_empty_of_le h, sum_empty]
    positivity
  · have : ∑ k ∈ Ioc m n, (1 / 2 ^ k : ℝ) = 1 / 2 ^ m - 1 / 2 ^ n := by
      induction n, h using Nat.le_induction with
      | base => simp
      | succ n h ih =>
        rw [sum_Ioc_succ_top h, ih, pow_succ]
        ring
    rw [this]
    exact sub_le_self _ (by positivity)

theorem tail_le {a : ℕ → ℕ → ℝ} (h : ∀ n, ∀ k ∈ Icc 1 n, a n k ≤ 1 / 2 ^ k) (m n : ℕ) :
    ∑ k ∈ Ioc m n, a n k ≤ 1 / 2 ^ m :=
  (sum_le_sum fun k hk => h n k (by simp only [mem_Ioc, mem_Icc] at hk ⊢; omega)).trans
    (geometric_tail m n)

theorem split (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ Icc 1 m, f k + ∑ k ∈ Ioc m n, f k := by
  have (j : ℕ) : Icc 1 j = Ioc 0 j := by ext; simp [Nat.succ_le_iff]
  rw [this, this, sum_Ioc_consecutive f (Nat.zero_le m) h]

theorem head_tendsto {a : ℕ → ℕ → ℝ} (h : Setting a) (m : ℕ) :
    Tendsto (fun n => ∑ k ∈ Icc 1 m, a n k) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum (Icc 1 m) fun k hk => h.2 k (mem_Icc.1 hk).1

/-- The second and the fourth condition are enough. The first and the third are not: `a n k = 1/n`
satisfies both, and the sum is always 1. If the second holds, the terms after the place `m` are
together at most `1/2^m`, for every `n`. -/
theorem nothing_gets_lost :
    (¬ Enough (fun a => ∀ n, ∀ k ∈ Icc 1 n, a n k ≤ 1 / k) ∧
      Enough (fun a => ∀ n, ∀ k ∈ Icc 1 n, a n k ≤ 1 / 2 ^ k) ∧
      ¬ Enough (fun a => ∀ n, ∀ k ∈ Icc 1 n, a n k ≤ 1) ∧
      Enough (fun a => ∀ n, ∀ k ∈ Icc 1 n, 100 < k → a n k = 0)) ∧
    (Setting (fun n _ => 1 / n) ∧ (∀ n : ℕ, ∀ k ∈ Icc 1 n, (1 / n : ℝ) ≤ 1 / k ∧ (1 / n : ℝ) ≤ 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∑ _k ∈ Icc 1 n, (1 / n : ℝ) = 1) ∧
    (∀ a : ℕ → ℕ → ℝ, (∀ n, ∀ k ∈ Icc 1 n, a n k ≤ 1 / 2 ^ k) →
      ∀ m n, ∑ k ∈ Ioc m n, a n k ≤ 1 / 2 ^ m) := by
  have set : Setting (fun n _ => 1 / n) :=
    ⟨fun n _ _ => by positivity, fun _ _ => tendsto_one_div_atTop_nhds_zero_nat⟩
  have small (n : ℕ) (k : ℕ) (hk : k ∈ Icc 1 n) : (1 / n : ℝ) ≤ 1 / k ∧ (1 / n : ℝ) ≤ 1 := by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hk
    have pk : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have kn : (k : ℝ) ≤ n := by exact_mod_cast h2
    exact ⟨one_div_le_one_div_of_le (by linarith) kn, (div_le_one (by linarith)).2 (by linarith)⟩
  have one (n : ℕ) (hn : 1 ≤ n) : ∑ _k ∈ Icc 1 n, (1 / n : ℝ) = 1 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp [this]
  have no : ¬ Tendsto (fun n : ℕ => ∑ _k ∈ Icc 1 n, (1 / n : ℝ)) atTop (𝓝 0) := fun h =>
    zero_ne_one (tendsto_nhds_unique h (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 1).mono fun n hn => (one n hn).symm)))
  refine ⟨⟨fun h => no (h _ set fun n k hk => (small n k hk).1), fun a ha h => ?_,
    fun h => no (h _ set fun n k hk => (small n k hk).2), fun a ha h => ?_⟩,
    ⟨set, small, one⟩, fun a h => tail_le h⟩
  · refine tendsto_order.2 ⟨fun c hc => .of_forall fun n => hc.trans_le (sum_nonneg (ha.1 n)),
      fun c hc => ?_⟩
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hc) (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [(head_tendsto ha m).eventually_lt_const (half_pos hc),
      eventually_ge_atTop m] with n h1 h2
    have h3 := tail_le h m n
    rw [div_pow, one_pow] at hm
    rw [split _ h2]
    linarith
  · refine (head_tendsto ha 100).congr' ((eventually_ge_atTop 100).mono fun n hn => ?_)
    change _ = ∑ k ∈ Icc 1 n, a n k
    rw [split _ hn, sum_eq_zero (s := Ioc 100 n) fun k hk => ?_, add_zero]
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hk
    exact h n k (mem_Icc.2 ⟨by omega, h2⟩) h1

theorem e_hasSum : HasSum (fun k : ℕ => 1 / (k.factorial : ℝ)) (Real.exp 1) :=
  Claim3.value_eq ▸ Claim3.has_value.hasSum

theorem s_lt_e (m : ℕ) : s m < Real.exp 1 := by
  have h := e_hasSum.summable.sum_le_tsum (range (m + 2)) fun k _ => by positivity
  rw [e_hasSum.tsum_eq, sum_range_succ] at h
  have : 0 < 1 / ((m + 1).factorial : ℝ) := by positivity
  unfold s
  linarith

/-- After the term `1/m!` less than `1/(m! · m)` is missing. -/
theorem missing_lt {m : ℕ} (hm : 1 ≤ m) : Real.exp 1 - s m < 1 / (m.factorial * m) := by
  -- the sums `s j + 1/(j! · j)` fall strictly
  have fall {j : ℕ} (hj : 1 ≤ j) : s (j + 1) + 1 / ((j + 1).factorial * (j + 1 : ℕ)) <
      s j + 1 / (j.factorial * j) := by
    have pj : (0 : ℝ) < j := by exact_mod_cast hj
    have pf : (0 : ℝ) < j.factorial := by positivity
    have e : s (j + 1) = s j + 1 / ((j + 1).factorial : ℝ) := by rw [s, s, sum_range_succ _ (j + 1)]
    have d : 1 / (j.factorial * j : ℝ) - 1 / ((j + 1 : ℝ) * j.factorial) -
        1 / ((j + 1 : ℝ) * j.factorial * (j + 1)) = 1 / (j.factorial * j * (j + 1) ^ 2) := by
      field_simp
      ring
    have : (0 : ℝ) < 1 / (j.factorial * j * (j + 1) ^ 2) := by positivity
    rw [e, Nat.factorial_succ]
    push_cast
    linarith
  have le {j : ℕ} (hj : m + 1 ≤ j) : s j ≤ s (m + 1) + 1 / ((m + 1).factorial * (m + 1 : ℕ)) := by
    have : s j + 1 / (j.factorial * j) ≤ s (m + 1) + 1 / ((m + 1).factorial * (m + 1 : ℕ)) := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (fall (by omega)).le.trans ih
    have h0 : (0 : ℝ) ≤ 1 / (j.factorial * j) := by positivity
    linarith
  have lim : Tendsto s atTop (𝓝 (Real.exp 1)) :=
    (tendsto_add_atTop_iff_nat 1).2 e_hasSum.tendsto_sum_nat
  have := le_of_tendsto lim ((eventually_ge_atTop (m + 1)).mono fun j hj => le hj)
  linarith [fall hm]

/-- What is missing after the term `1/m!` is more than 0 and less than `1/(m! · m)`. The smallest
`m ≥ 1` for which this bound is at most `1/1000` is 6, and for `1/100000` it is 8. From `m = 6` to
`m = 8` the bound and also what is really missing become more than seventy times smaller. -/
theorem how_many_terms :
    (∀ m : ℕ, 1 ≤ m → 0 < Real.exp 1 - ∑ k ∈ range (m + 1), 1 / (k.factorial : ℝ) ∧
      Real.exp 1 - ∑ k ∈ range (m + 1), 1 / (k.factorial : ℝ) < 1 / (m.factorial * m)) ∧
    IsLeast {m : ℕ | 1 ≤ m ∧ 1 / ((m.factorial : ℝ) * m) ≤ 1 / 1000} 6 ∧
    IsLeast {m : ℕ | 1 ≤ m ∧ 1 / ((m.factorial : ℝ) * m) ≤ 1 / 100000} 8 ∧
    (Nat.factorial 5 * 5 = 600 ∧ Nat.factorial 6 * 6 = 4320 ∧ Nat.factorial 7 * 7 = 35280 ∧
      Nat.factorial 8 * 8 = 322560) ∧
    70 * (1 / ((Nat.factorial 8 : ℝ) * 8)) < 1 / ((Nat.factorial 6 : ℝ) * 6) ∧
    70 * (Real.exp 1 - ∑ k ∈ range 9, 1 / (k.factorial : ℝ)) <
      Real.exp 1 - ∑ k ∈ range 7, 1 / (k.factorial : ℝ) := by
  refine ⟨fun m hm => ⟨sub_pos.2 (s_lt_e m), missing_lt hm⟩, ⟨⟨by norm_num, ?_⟩, ?_⟩,
    ⟨⟨by norm_num, ?_⟩, ?_⟩, by decide, ?_, ?_⟩
  · norm_num [Nat.factorial]
  · rintro m ⟨h1, h2⟩
    by_contra h
    have : m < 6 := by omega
    interval_cases m <;> norm_num [Nat.factorial] at h2
  · norm_num [Nat.factorial]
  · rintro m ⟨h1, h2⟩
    by_contra h
    have : m < 8 := by omega
    interval_cases m <;> norm_num [Nat.factorial] at h2
  · norm_num [Nat.factorial]
  · have h := missing_lt (m := 8) (by norm_num)
    have e : s 8 = ∑ k ∈ range 7, 1 / (k.factorial : ℝ) + 1 / 5040 + 1 / 40320 := by
      rw [s, sum_range_succ, sum_range_succ]
      norm_num [Nat.factorial]
    change 70 * (Real.exp 1 - s 8) < _
    norm_num [Nat.factorial] at h
    linarith

/-- The value is a fraction of two integers, and the second is not 0. -/
def IsFraction (v : ℝ) : Prop := ∃ p q : ℤ, q ≠ 0 ∧ v = p / q

/-- `e` is not a fraction: `q!` times what is missing after the term `1/q!` would be a whole number
strictly between 0 and 1. -/
theorem e_not_fraction : ¬ IsFraction (Real.exp 1) := by
  rintro ⟨p, q, hq, h⟩
  set n := q.natAbs with hn
  have n1 : 1 ≤ n := Int.natAbs_pos.2 hq
  have pf : (0 : ℝ) < n.factorial := by positivity
  have whole : ∃ z : ℤ, (n.factorial : ℝ) * Real.exp 1 = z := by
    obtain ⟨c, hc⟩ : q ∣ (n.factorial : ℤ) :=
      Int.natAbs_dvd.1 (by exact_mod_cast Nat.dvd_factorial n1 le_rfl)
    refine ⟨c * p, ?_⟩
    have hc' : (n.factorial : ℝ) = q * c := by exact_mod_cast hc
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    rw [h, hc']
    push_cast
    field_simp
  have part : ∃ z : ℤ, (n.factorial : ℝ) * s n = z := by
    refine ⟨∑ k ∈ range (n + 1), ((n.factorial / k.factorial : ℕ) : ℤ), ?_⟩
    rw [s, mul_sum]
    rw [Int.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Int.cast_natCast, Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (mem_range.1 hk)))
      (by positivity), mul_one_div]
  obtain ⟨z, hz⟩ := whole
  obtain ⟨w, hw⟩ := part
  have lo : (0 : ℝ) < ((z - w : ℤ) : ℝ) := by
    push_cast
    rw [← hz, ← hw, ← mul_sub]
    exact mul_pos pf (sub_pos.2 (s_lt_e n))
  have hi : ((z - w : ℤ) : ℝ) < 1 := by
    push_cast
    rw [← hz, ← hw, ← mul_sub]
    have h1 := mul_lt_mul_of_pos_left (missing_lt n1) pf
    have h2 : (n.factorial : ℝ) * (1 / (n.factorial * n)) = 1 / n := by field_simp
    have h3 : (1 : ℝ) / n ≤ 1 := (div_le_one (by exact_mod_cast n1)).2 (by exact_mod_cast n1)
    linarith
  have lo' : 0 < z - w := by exact_mod_cast lo
  have hi' : z - w < 1 := by exact_mod_cast hi
  omega

/-- Partial sums from 1 on, for a sum that begins with `k = 0`. -/
theorem valueIs_of_hasSum {f : ℕ → ℝ} {v : ℝ} (h : HasSum f v) : ValueIs f (v - f 0) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 h.tendsto_sum_nat
  refine (h1.sub_const (f 0)).congr fun n => ?_
  rw [OverTheEdge.S_eq, sum_range_succ']
  ring

/-- The first sum has the value `3 (e - 1)` and the last `e - 1 - 1 - 1/2`; neither is a fraction.
The second and the third both have the value 1, because in the partial sums everything
cancels but the first 1 and a last term that goes to 0. -/
theorem which_are_fractions :
    ((∀ v, ValueIs (fun k => 3 / k.factorial) v → ¬ IsFraction v) ∧
      (∀ v, ValueIs (fun k => 1 / (k * (k + 1))) v → IsFraction v) ∧
      (∀ v, ValueIs (fun k => k / (k + 1).factorial) v → IsFraction v) ∧
      (∀ v, ValueIs (fun k => 1 / (k + 2).factorial) v → ¬ IsFraction v)) ∧
    ValueIs (fun k => 3 / k.factorial) (3 * (Real.exp 1 - 1)) ∧
    ValueIs (fun k => 1 / (k * (k + 1))) 1 ∧
    ValueIs (fun k => k / (k + 1).factorial) 1 ∧
    ValueIs (fun k => 1 / (k + 2).factorial) (Real.exp 1 - 1 - 1 - 1 / 2) ∧
    (∀ k : ℕ, 1 ≤ k → (1 / (k * (k + 1)) : ℝ) = 1 / k - 1 / (k + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → (k / (k + 1).factorial : ℝ) = 1 / k.factorial - 1 / (k + 1).factorial) := by
  have v0 : ValueIs (fun k => 3 / k.factorial) (3 * (Real.exp 1 - 1)) := by
    have h := valueIs_of_hasSum (e_hasSum.mul_left 3)
    simp only [mul_one_div] at h
    convert h using 1
    norm_num
    ring
  have v3 : ValueIs (fun k => 1 / (k + 2).factorial) (Real.exp 1 - 1 - 1 - 1 / 2) := by
    have h := valueIs_of_hasSum ((hasSum_nat_add_iff' (f := fun k : ℕ => 1 / (k.factorial : ℝ))
      2).2 e_hasSum)
    convert h using 1
    norm_num [sum_range_succ, Nat.factorial]
    ring
  have t1 (k : ℕ) (hk : 1 ≤ k) : (1 / (k * (k + 1)) : ℝ) = 1 / k - 1 / (k + 1) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
    ring
  have t2 (k : ℕ) : (k / (k + 1).factorial : ℝ) = 1 / k.factorial - 1 / (k + 1).factorial := by
    have : (0 : ℝ) < k.factorial := by positivity
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  -- a sum of differences `g k - g (k + 1)` with `g 1 = 1` and `g` going to 0
  have tele (f g : ℕ → ℝ) (h : ∀ k ≥ 1, f k = g k - g (k + 1)) (h1 : g 1 = 1)
      (h0 : Tendsto g atTop (𝓝 0)) : ValueIs f 1 := by
    have e (n : ℕ) : OverTheEdge.S f n = 1 - g (n + 1) := by
      rw [OverTheEdge.S_eq, sum_congr rfl fun i _ => h (i + 1) (by omega),
        sum_range_sub' (fun i => g (i + 1)), h1]
    unfold ValueIs
    rw [show OverTheEdge.S f = fun n => 1 - g (n + 1) from funext e]
    simpa using ((tendsto_add_atTop_iff_nat 1).2 h0).const_sub 1
  have v1 : ValueIs (fun k => 1 / (k * (k + 1))) 1 :=
    tele _ (fun k => 1 / k) (fun k hk => by rw [t1 k hk]; push_cast; rfl) (by norm_num)
      tendsto_one_div_atTop_nhds_zero_nat
  have v2 : ValueIs (fun k => k / (k + 1).factorial) 1 :=
    tele _ (fun k => 1 / k.factorial) (fun k _ => t2 k) (by norm_num)
      e_hasSum.summable.tendsto_atTop_zero
  have one : IsFraction 1 := ⟨1, 1, one_ne_zero, by norm_num⟩
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩, v0, v1, v2, v3, t1,
    fun k _ => t2 k⟩
  · rw [(value_unique v0 v).1 hv]
    rintro ⟨p, q, hq, h⟩
    refine e_not_fraction ⟨p + 3 * q, 3 * q, by omega, ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp at h ⊢
    linarith
  · rwa [(value_unique v1 v).1 hv]
  · rwa [(value_unique v2 v).1 hv]
  · rw [(value_unique v3 v).1 hv]
    rintro ⟨p, q, hq, h⟩
    refine e_not_fraction ⟨2 * p + 5 * q, 2 * q, by omega, ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp at h ⊢
    linarith

/-- If a sequence goes to `e^c`, then `e^N` is its limit only for `N = c`. -/
theorem power_iff {f : ℕ → ℝ} {c : ℝ} (h : Tendsto f atTop (𝓝 (Real.exp c))) (N : ℝ) :
    Tendsto f atTop (𝓝 (Real.exp N)) ↔ N = c := by
  constructor
  · intro h'
    exact Real.exp_injective (tendsto_nhds_unique h' h)
  · rintro rfl
    exact h

/-- The first expression goes to `e^N` exactly for `N = 3`, the second exactly for `N = 6`. They are
the third power of `(1 + 1/(2n))^(2n)`, which goes to `e`, and the square of `(1 + 3/n)^n`, which
goes to `e^3`. -/
theorem which_power :
    (∀ N : ℝ, Tendsto (fun n : ℕ => (1 + 1 / (2 * (n : ℝ))) ^ (6 * n)) atTop (𝓝 (Real.exp N)) ↔
      N = 3) ∧
    (∀ N : ℝ, Tendsto (fun n : ℕ => (1 + 3 / (n : ℝ)) ^ (2 * n)) atTop (𝓝 (Real.exp N)) ↔
      N = 6) ∧
    (∀ n : ℕ, (1 + 1 / (2 * (n : ℝ))) ^ (6 * n) = ((1 + 1 / (2 * (n : ℝ))) ^ (2 * n)) ^ 3) ∧
    Tendsto (fun n : ℕ => (1 + 1 / (2 * (n : ℝ))) ^ (2 * n)) atTop (𝓝 (Real.exp 1)) ∧
    (∀ n : ℕ, (1 + 3 / (n : ℝ)) ^ (2 * n) = ((1 + 3 / (n : ℝ)) ^ n) ^ 2) ∧
    Tendsto (fun n : ℕ => (1 + 3 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 3)) := by
  have inner : Tendsto (fun n : ℕ => (1 + 1 / (2 * (n : ℝ))) ^ (2 * n)) atTop
      (𝓝 (Real.exp 1)) := by
    have h : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id
    refine (Claim1.x_tendsto.comp h).congr fun n => ?_
    simp [Claim1.x]
  have three := Real.tendsto_one_add_div_pow_exp 3
  have p1 (n : ℕ) : (1 + 1 / (2 * (n : ℝ))) ^ (6 * n) = ((1 + 1 / (2 * (n : ℝ))) ^ (2 * n)) ^ 3 := by
    rw [← pow_mul]; congr 1; ring
  have p2 (n : ℕ) : (1 + 3 / (n : ℝ)) ^ (2 * n) = ((1 + 3 / (n : ℝ)) ^ n) ^ 2 := by
    rw [← pow_mul]; congr 1; ring
  refine ⟨power_iff ?_, power_iff ?_, p1, inner, p2, three⟩
  · have h := inner.pow 3
    rw [← Real.exp_natCast_mul, show ((3 : ℕ) : ℝ) * 1 = 3 by norm_num] at h
    exact h.congr fun n => (p1 n).symm
  · have h := three.pow 2
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * 3 = 6 by norm_num] at h
    exact h.congr fun n => (p2 n).symm

/-- The first, the third and the fourth inequality hold for every real number, the second does not:
for `x = -3` it says that 4 is at most `e^(-6)`. All come from `1 + t ≤ e^t`. An inequality `a ≤ b`
may be squared if `a` is not negative; from `-2 ≤ 1` does not follow `4 ≤ 1`. -/
theorem for_every_number :
    ((∀ x : ℝ, 1 - x ≤ Real.exp (-x)) ∧ (¬ ∀ x : ℝ, (1 + x) ^ 2 ≤ Real.exp (2 * x)) ∧
      (∀ x : ℝ, x < Real.exp x) ∧ ∀ x : ℝ, 1 + x ^ 2 ≤ Real.exp (x ^ 2)) ∧
    (∀ t : ℝ, 1 + t ≤ Real.exp t) ∧
    (((1 : ℝ) + -3) ^ 2 = 4 ∧ Real.exp (2 * -3) = Real.exp (-6) ∧ Real.exp (-6) < 4) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → a ^ 2 ≤ b ^ 2) ∧ ((-2 : ℝ) ≤ 1 ∧ ¬ (-2 : ℝ) ^ 2 ≤ 1 ^ 2) := by
  have tangent (t : ℝ) : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have small : Real.exp (-6) < 4 := (Real.exp_lt_one_iff.2 (by norm_num)).trans (by norm_num)
  have six : Real.exp (2 * -3) = Real.exp (-6) := by norm_num
  refine ⟨⟨fun x => ?_, fun h => ?_, fun x => ?_, fun x => tangent _⟩, tangent,
    ⟨by norm_num, six, small⟩, fun a b h0 h => pow_le_pow_left₀ h0 h 2, by norm_num, by norm_num⟩
  · simpa [sub_eq_add_neg] using tangent (-x)
  · have := h (-3)
    rw [six] at this
    norm_num at this
    linarith
  · linarith [tangent x]

end Arche.Drills.Items.TheGenerousBank

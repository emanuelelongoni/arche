import Mathlib
import Arche.Lessons.AnalyticPrimes.Mertens
import Arche.Lessons.ArithmeticFunctions.HarmonicSum

namespace Arche.Lessons.ElementaryPrimes.HardyRamanujan
open Finset Real Filter Topology
open ArithmeticFunction hiding log
open AnalyticPrimes.Mertens (primes S reciprocal)
open ArithmeticFunctions.HarmonicSum (multiples)
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega
noncomputable section

lemma one_lt_log {x : ℝ} (hx : 3 ≤ x) : 1 < log x := by
  rw [lt_log_iff_exp_lt (by linarith)]
  exact exp_one_lt_three.trans_le hx

lemma L_mono {x : ℝ} (hx : 3 ≤ x) : 0 < log (log 3) ∧ log (log 3) ≤ log (log x) :=
  ⟨log_pos (one_lt_log le_rfl), log_le_log (by linarith [one_lt_log (le_refl (3:ℝ))])
    (log_le_log (by norm_num) hx)⟩

lemma tendsto_L : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop

lemma mem_primes {x : ℝ} {p : ℕ} : p ∈ primes x ↔ p ≤ ⌊x⌋₊ ∧ p.Prime := by
  simp [primes]

lemma card_floor (x : ℝ) : ((Icc 1 ⌊x⌋₊).card : ℝ) = ⌊x⌋₊ := by simp

/-- The number of distinct prime factors as a sum over all primes up to the bound. -/
lemma omega_sum {x : ℝ} {n : ℕ} (hn : n ∈ Icc 1 ⌊x⌋₊) :
    (ω n : ℝ) = ∑ p ∈ primes x, if p ∣ n then 1 else 0 := by
  rw [mem_Icc] at hn
  rw [← sum_filter, sum_const, nsmul_one, cardDistinctFactors_eq_length_dedup_primeFactorsList, ← List.card_toFinset]
  congr 2
  ext p
  simp only [List.mem_toFinset, Nat.mem_primeFactorsList', mem_filter, mem_primes]
  exact ⟨fun h => ⟨⟨(Nat.le_of_dvd hn.1 h.2.1).trans hn.2, h.1⟩, h.2.1⟩,
    fun h => ⟨h.1.2, h.2, by omega⟩⟩

lemma count {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    x / d - 1 ≤ (((Icc 1 ⌊x⌋₊).filter (d ∣ ·)).card : ℝ) ∧
      (((Icc 1 ⌊x⌋₊).filter (d ∣ ·)).card : ℝ) ≤ x / d := by
  rw [multiples _ _ hd, ← Nat.floor_div_natCast]
  exact ⟨(Nat.sub_one_lt_floor _).le, Nat.floor_le (by positivity)⟩

/-- Step 1, first moment. -/
lemma first_moment {x : ℝ} (hx : 0 ≤ x) :
    x * S x - x ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (ω n : ℝ) := by
  rw [sum_congr rfl fun n hn => omega_sum hn, sum_comm]
  have hc : ((primes x).card : ℝ) ≤ x := by
    refine le_trans ?_ (Nat.floor_le hx)
    rw [← card_floor]
    exact_mod_cast card_le_card fun p hp =>
      mem_Icc.mpr ⟨(mem_primes.mp hp).2.pos, (mem_primes.mp hp).1⟩
  have h : ∑ p ∈ primes x, (x / p - 1) ≤
      ∑ p ∈ primes x, ∑ n ∈ Icc 1 ⌊x⌋₊, if p ∣ n then (1:ℝ) else 0 := by
    refine sum_le_sum fun p hp => ?_
    rw [← sum_filter, sum_const, nsmul_one]
    exact (count hx (mem_primes.mp hp).2.pos).1
  have e : ∑ p ∈ primes x, (x / p - 1) = x * S x - (primes x).card := by
    rw [sum_sub_distrib, S, mul_sum]
    simp [div_eq_mul_inv]
  linarith

/-- Step 1, second moment: count the pairs of primes that divide the same number. -/
lemma second_moment {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (ω n : ℝ) ^ 2 ≤ x * S x ^ 2 + x * S x := by
  have e : ∑ n ∈ Icc 1 ⌊x⌋₊, (ω n : ℝ) ^ 2 = ∑ p ∈ primes x, ∑ q ∈ primes x,
      (((Icc 1 ⌊x⌋₊).filter fun n => p ∣ n ∧ q ∣ n).card : ℝ) := by
    calc _ = ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ primes x, ∑ q ∈ primes x,
          (if p ∣ n ∧ q ∣ n then (1:ℝ) else 0) := by
          refine sum_congr rfl fun n hn => ?_
          rw [omega_sum hn, sq, sum_mul_sum]
          refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
          by_cases h : p ∣ n <;> by_cases h' : q ∣ n <;> simp [h, h']
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun q _ => ?_
          rw [← sum_filter, sum_const, nsmul_one]
  have b : ∀ p ∈ primes x, ∀ q ∈ primes x,
      (((Icc 1 ⌊x⌋₊).filter fun n => p ∣ n ∧ q ∣ n).card : ℝ) ≤
        x * (1 / p * (1 / q)) + if p = q then x * (1 / p) else 0 := by
    intro p hp q hq
    have pp := (mem_primes.mp hp).2
    have qp := (mem_primes.mp hq).2
    by_cases h : p = q
    · subst h
      have := (count hx pp.pos).2
      simp only [and_self, ite_true]
      have : (0:ℝ) ≤ x * (1 / p * (1 / p)) := by positivity
      have e : x * (1 / (p:ℝ)) = x / p := by ring
      linarith
    · have hs : ((Icc 1 ⌊x⌋₊).filter fun n => p ∣ n ∧ q ∣ n) =
          (Icc 1 ⌊x⌋₊).filter (p * q ∣ ·) := by
        refine filter_congr fun n _ => ⟨fun k => ?_, fun k => ?_⟩
        · exact ((Nat.coprime_primes pp qp).mpr h).mul_dvd_of_dvd_of_dvd k.1 k.2
        · exact ⟨(dvd_mul_right _ _).trans k, (dvd_mul_left _ _).trans k⟩
      rw [hs, ite_eq_right h, add_zero]
      refine (count hx (Nat.mul_pos pp.pos qp.pos)).2.trans (le_of_eq ?_)
      push_cast
      rw [one_div_mul_one_div, mul_one_div]
  rw [e]
  refine (sum_le_sum fun p hp => sum_le_sum fun q hq => b p hp q hq).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_ite_eq]
  rw [sum_congr rfl (g := fun p : ℕ => x * (1 / (p:ℝ))) fun p hp => ite_eq_left hp]
  simp only [← mul_sum, ← sum_mul]
  rw [S, sq]

/-- Step 2, part (a). -/
theorem turan : ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((ω n : ℝ) - log (log x)) ^ 2 ≤ C * x * log (log x) := by
  obtain ⟨B, hB⟩ := reciprocal
  set c := |B| + 8 with hc
  have c1 : 1 ≤ c := by linarith [abs_nonneg B]
  set l := log (log (3:ℝ)) with hl
  refine ⟨(4 * c + 3) + (c ^ 2 + c) / l, fun x hx => ?_⟩
  obtain ⟨l0, hL⟩ := L_mono hx
  set L := log (log x) with hLd
  have L0 : 0 < L := l0.trans_le hL
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hP : |S x - L| ≤ c := by
    have h1 := hB x (by linarith)
    have h2 : 8 / log x ≤ 8 := div_le_self (by norm_num) (one_lt_log hx).le
    calc |S x - L| = |(S x - L - B) + B| := by ring_nf
      _ ≤ |S x - L - B| + |B| := abs_add_le _ _
      _ ≤ c := by linarith
  obtain ⟨p1, p2⟩ := abs_le.mp hP
  have P0 : 0 ≤ S x := sum_nonneg fun p _ => by positivity
  have m1 : x * L - (c + 1) * x ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (ω n : ℝ) := by
    have := first_moment hx0
    nlinarith
  have m2 : ∑ n ∈ Icc 1 ⌊x⌋₊, (ω n : ℝ) ^ 2 ≤ x * (L + c) ^ 2 + x * (L + c) := by
    refine (second_moment hx0).trans ?_
    have : S x ^ 2 ≤ (L + c) ^ 2 := pow_le_pow_left₀ P0 (by linarith) 2
    gcongr
    linarith
  have ex : ∑ n ∈ Icc 1 ⌊x⌋₊, ((ω n : ℝ) - L) ^ 2 =
      ∑ n ∈ Icc 1 ⌊x⌋₊, (ω n : ℝ) ^ 2 - 2 * L * ∑ n ∈ Icc 1 ⌊x⌋₊, (ω n : ℝ) +
        ⌊x⌋₊ * L ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← card_floor, ← nsmul_eq_mul, ← sum_const,
      ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have hf : (⌊x⌋₊ : ℝ) * L ^ 2 ≤ x * L ^ 2 := by
    gcongr
    exact Nat.floor_le hx0
  have m3 := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ 2 * L)
  have m4 : c ^ 2 + c ≤ (c ^ 2 + c) / l * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l0]
    gcongr
  have m5 := mul_le_mul_of_nonneg_left m4 hx0
  rw [ex]
  nlinarith

/-- The share of the `n ≤ x` with `|g(n) - ln ln x| > ε ln ln x`. -/
def share (g : ℕ → ℕ) (ε x : ℝ) : ℝ :=
  (((Icc 1 ⌊x⌋₊).filter fun n =>
    ε * log (log x) < |(g n : ℝ) - log (log x)|).card : ℝ) / x

lemma to_zero (A : ℝ) : Tendsto (fun x : ℝ => A / log (log x)) atTop (𝓝 0) :=
  tendsto_L.const_div_atTop A

/-- Step 3, the version with `ln ln x`: Chebyshev's inequality. -/
theorem share_omega {ε : ℝ} (he : 0 < ε) : Tendsto (share ω ε) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := turan
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun x hx => by unfold share; positivity)
    ((eventually_ge_atTop (3:ℝ)).mono fun x hx => ?_) (to_zero (C / ε ^ 2))
  have L0 := (L_mono hx).1.trans_le (L_mono hx).2
  have hx0 : 0 < x := by linarith
  unfold share
  set L := log (log x)
  set T := (Icc 1 ⌊x⌋₊).filter fun n => ε * L < |(ω n : ℝ) - L|
  have h : (T.card : ℝ) * (ε * L) ^ 2 ≤ C * x * L := by
    refine le_trans ?_ (hC x hx)
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun n hn => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
    rw [← sq_abs ((ω n : ℝ) - L)]
    exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2.le 2
  rw [div_le_iff₀ hx0, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ L0
  nlinarith

/-- Step 3, the passage from `ln ln x` to `ln ln n`, for any function. -/
theorem transfer (g : ℕ → ℕ) (hg : ∀ ε : ℝ, 0 < ε → Tendsto (share g ε) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun x : ℝ => (((Icc 3 ⌊x⌋₊).filter fun n : ℕ =>
      ε * log (log n) < |(g n : ℝ) - log (log n)|).card : ℝ) / x) atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => 1 / √x + share g (ε / 2) x) atTop (𝓝 0) := by
    simpa using (tendsto_sqrt_atTop.const_div_atTop 1).add (hg (ε / 2) (by positivity))
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun x hx => by positivity) ?_ hs
  filter_upwards [eventually_ge_atTop (3:ℝ),
    tendsto_L.eventually_ge_atTop ((ε * log 2 + log 2) * (2 / ε))] with x hx hL
  have hx0 : 0 < x := by linarith
  have hL' : ε * log 2 + log 2 ≤ ε / 2 * log (log x) := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ ε / 2)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have key : ((Icc 3 ⌊x⌋₊).filter fun n : ℕ => ε * log (log n) < |(g n : ℝ) - log (log n)|) ⊆
      Icc 1 ⌊√x⌋₊ ∪ (Icc 1 ⌊x⌋₊).filter fun n =>
        ε / 2 * log (log x) < |(g n : ℝ) - log (log x)| := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_union] at hn ⊢
    obtain ⟨⟨h3, hn'⟩, h⟩ := hn
    by_cases hq : n ≤ ⌊√x⌋₊
    · exact .inl ⟨by omega, hq⟩
    refine .inr ⟨⟨by omega, hn'⟩, ?_⟩
    have hq' : √x < n := by
      rw [not_le] at hq
      exact (Nat.floor_lt (sqrt_nonneg _)).mp hq
    have h3' : (3:ℝ) ≤ n := by exact_mod_cast h3
    have hnx : (n:ℝ) ≤ x := (Nat.cast_le.mpr hn').trans (Nat.floor_le hx0.le)
    have up : log (log n) ≤ log (log x) :=
      log_le_log (by linarith [one_lt_log h3']) (log_le_log (by linarith) hnx)
    have lo : log (log x) - log 2 ≤ log (log n) := by
      have h1 : log x / 2 ≤ log n := by
        rw [← log_sqrt hx0.le]
        exact log_le_log (sqrt_pos.mpr hx0) hq'.le
      rw [← log_div (by linarith [one_lt_log hx]) two_ne_zero]
      exact log_le_log (by linarith [one_lt_log hx]) h1
    have t : |(g n : ℝ) - log (log n)| ≤ |(g n : ℝ) - log (log x)| + log 2 := by
      calc _ = |((g n : ℝ) - log (log x)) + (log (log x) - log (log n))| := by ring_nf
        _ ≤ |(g n : ℝ) - log (log x)| + |log (log x) - log (log n)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_of_nonneg (by linarith : 0 ≤ log (log x) - log (log n))]
          linarith
    have := mul_le_mul_of_nonneg_left lo he.le
    nlinarith
  have hc : (((Icc 3 ⌊x⌋₊).filter fun n : ℕ =>
      ε * log (log n) < |(g n : ℝ) - log (log n)|).card : ℝ) ≤
      √x + (((Icc 1 ⌊x⌋₊).filter fun n =>
        ε / 2 * log (log x) < |(g n : ℝ) - log (log x)|).card : ℝ) := by
    refine (Nat.cast_le.mpr ((card_le_card key).trans (card_union_le _ _))).trans ?_
    push_cast
    rw [card_floor]
    gcongr
    exact Nat.floor_le (sqrt_nonneg _)
  refine (div_le_div_of_nonneg_right hc hx0.le).trans (le_of_eq ?_)
  rw [add_div, share, sqrt_div_self', one_div]

/-- Restricting to `3 ≤ n` in the version with `ln ln x`. -/
lemma from_three (g : ℕ → ℕ) {ε : ℝ} (hg : Tendsto (share g ε) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (((Icc 3 ⌊x⌋₊).filter fun n : ℕ =>
      ε * log (log x) < |(g n : ℝ) - log (log x)|).card : ℝ) / x) atTop (𝓝 0) := by
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun x hx => by positivity)
    ((eventually_ge_atTop 0).mono fun x hx => ?_) hg
  unfold share
  gcongr
  norm_num

/-- Step 4: `Ω(n) - ω(n)` counts the powers `p^k` with `k ≥ 2` that divide `n`. -/
lemma excess {x : ℝ} {n : ℕ} (hn : n ∈ Icc 1 ⌊x⌋₊) :
    (Ω n : ℝ) - ω n =
      ∑ p ∈ primes x, ∑ k ∈ Icc 2 ⌊x⌋₊, if p ^ k ∣ n then (1:ℝ) else 0 := by
  have hn' := mem_Icc.mp hn
  have h : (Ω n : ℝ) = ∑ p ∈ primes x, (n.factorization p : ℝ) := by
    rw [cardFactors_eq_sum_factorization, Finsupp.sum]
    push_cast
    refine sum_subset (fun p hp => ?_) fun p _ hp => ?_
    · rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      exact mem_primes.mpr ⟨(Nat.le_of_dvd hn'.1 hp.2.1).trans hn'.2, hp.1⟩
    · exact_mod_cast Finsupp.notMem_support_iff.mp hp
  rw [h, omega_sum hn, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have pp := (mem_primes.mp hp).2
  rw [Nat.factorization_eq_card_pow_dvd_of_lt pp hn'.1 (b := ⌊x⌋₊ + 1)
    (hn'.2.trans_lt ((Nat.lt_pow_self pp.one_lt).trans
      (Nat.pow_lt_pow_right pp.one_lt (Nat.lt_succ_self _))))]
  have e : Ico 1 (⌊x⌋₊ + 1) = insert 1 (Icc 2 ⌊x⌋₊) := by
    ext k; simp only [mem_Ico, mem_insert, mem_Icc]; omega
  rw [← nsmul_one, ← sum_const, sum_filter, e, sum_insert (by simp), pow_one]
  ring

lemma telescope (N : ℕ) : ∑ m ∈ Icc 2 N, 1 / ((m:ℝ) * (m - 1)) ≤ 1 := by
  rcases Nat.lt_or_ge N 1 with h | h
  · simp [show N = 0 by omega]
  have : ∑ m ∈ Icc 2 N, 1 / ((m:ℝ) * (m - 1)) = 1 - 1 / N := by
    induction N, h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have : (0:ℝ) < k := by exact_mod_cast hk
      rw [sum_Icc_succ_top (by omega), ih]
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      ring
  rw [this]
  have : (0:ℝ) ≤ 1 / N := by positivity
  linarith

lemma excess_sum {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((Ω n : ℝ) - ω n) ≤ x := by
  rw [sum_congr rfl fun n hn => excess hn, sum_comm]
  have b : ∀ p ∈ primes x, (∑ n ∈ Icc 1 ⌊x⌋₊, ∑ k ∈ Icc 2 ⌊x⌋₊,
      if p ^ k ∣ n then (1:ℝ) else 0) ≤ x * (1 / ((p:ℝ) * (p - 1))) := by
    intro p hp
    have pp := (mem_primes.mp hp).2
    have p2 : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
    rw [sum_comm]
    have r0 : (0:ℝ) ≤ 1 / p := by positivity
    have r1 : (1:ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    calc _ ≤ ∑ k ∈ Icc 2 ⌊x⌋₊, x * (1 / (p:ℝ)) ^ k := by
          refine sum_le_sum fun k _ => ?_
          rw [← sum_filter, sum_const, nsmul_one]
          refine (count hx (pow_pos pp.pos k)).2.trans (le_of_eq ?_)
          push_cast
          rw [one_div_pow, mul_one_div]
      _ = x * ∑ k ∈ Icc 2 ⌊x⌋₊, (1 / (p:ℝ)) ^ k := by rw [mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hx
          have hs := (hasSum_geometric_of_lt_one r0 r1).mul_left ((1 / (p:ℝ)) ^ 2)
          have : ∑ k ∈ Icc 2 ⌊x⌋₊, (1 / (p:ℝ)) ^ k =
              ∑ j ∈ range (⌊x⌋₊ + 1 - 2), (1 / (p:ℝ)) ^ 2 * (1 / (p:ℝ)) ^ j := by
            rw [show Icc 2 ⌊x⌋₊ = Ico 2 (⌊x⌋₊ + 1) by ext; simp, sum_Ico_eq_sum_range]
            exact sum_congr rfl fun j _ => pow_add _ _ _
          rw [this]
          refine (sum_le_hasSum _ (fun _ _ => by positivity) hs).trans (le_of_eq ?_)
          have : (p:ℝ) - 1 ≠ 0 := by linarith
          field_simp
  refine (sum_le_sum b).trans ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right hx (le_trans ?_ (telescope ⌊x⌋₊))
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun m hm _ => ?_
  · exact mem_Icc.mpr ⟨(mem_primes.mp hp).2.two_le, (mem_primes.mp hp).1⟩
  · have : (2:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
    have : (0:ℝ) ≤ m - 1 := by linarith
    positivity

/-- Step 4, the version with `ln ln x`. -/
theorem share_Omega {ε : ℝ} (he : 0 < ε) : Tendsto (share Ω ε) atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => (2 / ε) / log (log x) + share ω (ε / 2) x) atTop (𝓝 0) := by
    simpa using (to_zero (2 / ε)).add (share_omega (half_pos he))
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun x hx => by unfold share; positivity)
    ((eventually_ge_atTop (3:ℝ)).mono fun x hx => ?_) hs
  have L0 := (L_mono hx).1.trans_le (L_mono hx).2
  have hx0 : 0 < x := by linarith
  unfold share
  set L := log (log x)
  set T := (Icc 1 ⌊x⌋₊).filter fun n => ε / 2 * L < (Ω n : ℝ) - ω n
  have hT : (T.card : ℝ) ≤ x * ((2 / ε) / L) := by
    have : (T.card : ℝ) * (ε / 2 * L) ≤ x := by
      refine le_trans ?_ (excess_sum hx0.le)
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun n hn => (mem_filter.mp hn).2.le).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ => ?_)
      rw [excess hn]
      positivity
    rw [← le_div_iff₀ (by positivity)] at this
    refine this.trans (le_of_eq ?_)
    field_simp
  have key : ((Icc 1 ⌊x⌋₊).filter fun n => ε * L < |(Ω n : ℝ) - L|) ⊆
      T ∪ (Icc 1 ⌊x⌋₊).filter fun n => ε / 2 * L < |(ω n : ℝ) - L| := by
    intro n hn
    obtain ⟨hn, h⟩ := mem_filter.mp hn
    by_contra hc
    simp only [mem_union, T, mem_filter, hn, true_and, not_or, not_lt] at hc
    have h0 : 0 ≤ (Ω n : ℝ) - ω n := by rw [excess hn]; positivity
    have := abs_add_le ((Ω n : ℝ) - ω n) (ω n - L)
    rw [abs_of_nonneg h0, sub_add_sub_cancel] at this
    linarith [hc.1, hc.2]
  have hc := (Nat.cast_le (α := ℝ)).mpr ((card_le_card key).trans (card_union_le _ _))
  push_cast at hc
  rw [div_le_iff₀ hx0, add_mul, div_mul_cancel₀ _ hx0.ne']
  linarith

lemma pow_log {a b : ℝ} (m n : ℕ) (ha : 0 < a) (h : a ^ m < b ^ n) :
    m * log a < n * log b := by
  rw [← log_pow, ← log_pow]
  exact log_lt_log (pow_pos ha m) h

/-- The remark `ln ln 10^100 = 5.43…`. -/
theorem googol : 5.43 < log (log (10 ^ 100)) ∧ log (log (10 ^ 100)) < 5.44 := by
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have a := pow_log (a := 2) (b := 10) 93 28 two_pos (by norm_num)
  have b := pow_log (a := 10) (b := 2) 59 196 (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at a b
  have e : log ((10:ℝ) ^ 100) = 100 * log 10 := by rw [log_pow]; norm_num
  have u : exp 0.67875 ≤ 1.9715 := by
    refine (exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by norm_num)).trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  have l : 1.97385 ≤ exp 0.68 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ, Nat.factorial]
  rw [e]
  constructor
  · rw [lt_log_iff_exp_lt (by linarith), show (5.43:ℝ) = (8:ℕ) * 0.67875 by norm_num,
      exp_natCast_mul]
    refine (pow_le_pow_left₀ (exp_pos _).le u 8).trans_lt ?_
    norm_num at *
    linarith
  · rw [log_lt_iff_lt_exp (by linarith), show (5.44:ℝ) = (8:ℕ) * 0.68 by norm_num,
      exp_natCast_mul]
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) l 8)
    norm_num at *
    linarith

/-- nt.elementary-primes.hardy-ramanujan.proof, parts (a), (b) and (c), with both versions of
(b) and of (c). -/
theorem hardy_ramanujan :
    (∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((ω n : ℝ) - log (log x)) ^ 2 ≤ C * x * log (log x)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun x : ℝ => (((Icc 3 ⌊x⌋₊).filter fun n : ℕ =>
        ε * log (log n) < |(ω n : ℝ) - log (log n)|).card : ℝ) / x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => (((Icc 3 ⌊x⌋₊).filter fun n : ℕ =>
        ε * log (log x) < |(ω n : ℝ) - log (log x)|).card : ℝ) / x) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun x : ℝ => (((Icc 3 ⌊x⌋₊).filter fun n : ℕ =>
        ε * log (log n) < |(Ω n : ℝ) - log (log n)|).card : ℝ) / x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => (((Icc 3 ⌊x⌋₊).filter fun n : ℕ =>
        ε * log (log x) < |(Ω n : ℝ) - log (log x)|).card : ℝ) / x) atTop (𝓝 0)) :=
  ⟨turan,
    fun _ he => ⟨transfer _ (fun _ h => share_omega h) he, from_three _ (share_omega he)⟩,
    fun _ he => ⟨transfer _ (fun _ h => share_Omega h) he, from_three _ (share_Omega he)⟩⟩

end
end Arche.Lessons.ElementaryPrimes.HardyRamanujan

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FadingWeights.Claim8

open Filter Finset Topology

/-!
Certificate for the claim `m8` of `dev.ana.series.abel.fading-weights`, stated in the problem
"Another rhythm for the lamp". All sequences of states of the lamp are numbered from 1.
-/

/-- The average `(u 1 + ... + u n) / n`. -/
noncomputable def average (u : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Icc 1 n, u i) / n

/-- The rhythm 1, 0, 0, 1, 0, 0, ... -/
def slow (n : ℕ) : ℝ := if (n - 1) % 3 = 0 then 1 else 0

/-- The rhythm 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, ... -/
def five (n : ℕ) : ℝ := if (n - 1) % 7 < 5 then 1 else 0

/-- The terms of `1 - 1 + 0 + 1 - 1 + 0 + ...`, numbered from 0. -/
def term (n : ℕ) : ℝ := if n % 3 = 0 then 1 else if n % 3 = 1 then -1 else 0

open Classical in
/-- The rhythm that is 1 at the places `n` with `4^j ≤ n < 2 * 4^j` for some `j`. -/
noncomputable def longer (n : ℕ) : ℝ := if ∃ j : ℕ, 4 ^ j ≤ n ∧ n < 2 * 4 ^ j then 1 else 0

/-- If the first `n` members add up to `L n`, up to an error that stays bounded, the averages go
to `L`. -/
lemma limit {u : ℕ → ℝ} {L C : ℝ} (h : ∀ n : ℕ, |∑ i ∈ Icc 1 n, u i - L * n| ≤ C) :
    Tendsto (average u) atTop (𝓝 L) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (0 : ℝ) < n := by exact_mod_cast hn
  have e : average u n - L = (∑ i ∈ Icc 1 n, u i - L * n) / n := by
    rw [average]
    field_simp
  rw [e, norm_div, Real.norm_natCast]
  exact div_le_div_of_nonneg_right (h n) p.le

lemma slowSum (n : ℕ) : ∑ i ∈ Icc 1 n, slow i = ((n + 2) / 3 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, slow, Nat.add_sub_cancel]
    split_ifs
    · rw [show (n + 1 + 2) / 3 = (n + 2) / 3 + 1 by omega]
      push_cast
      rfl
    · rw [show (n + 1 + 2) / 3 = (n + 2) / 3 by omega, add_zero]

lemma fiveSum (n : ℕ) : ∑ i ∈ Icc 1 n, five i = (5 * (n / 7) + min (n % 7) 5 : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, five, Nat.add_sub_cancel]
    split_ifs
    · rw [show 5 * ((n + 1) / 7) + min ((n + 1) % 7) 5 = 5 * (n / 7) + min (n % 7) 5 + 1 by omega]
      push_cast
      rfl
    · rw [show 5 * ((n + 1) / 7) + min ((n + 1) % 7) 5 = 5 * (n / 7) + min (n % 7) 5 by omega,
        add_zero]

lemma termSum (n : ℕ) : ∑ i ∈ range (n + 1), term i = slow (n + 1) := by
  induction n with
  | zero => simp [term, slow]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [slow, term, Nat.add_sub_cancel]
    have := Nat.mod_lt n (show 0 < 3 by norm_num)
    split_ifs <;> first | omega | norm_num

/-- The power series: take off the first three terms. -/
lemma series {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n => term n * x ^ n) (1 / (1 + x + x ^ 2)) := by
  have sm : Summable (fun n => term n * x ^ n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one h0 h1) (fun n => ?_)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg h0]
    refine mul_le_of_le_one_left (pow_nonneg h0 n) ?_
    unfold term
    split_ifs <;> norm_num
  have per (n : ℕ) : term (n + 3) * x ^ (n + 3) = x ^ 3 * (term n * x ^ n) := by
    have : term (n + 3) = term n := by simp only [term, Nat.add_mod_right]
    rw [this]
    ring
  have h := sm.sum_add_tsum_nat_add 3
  simp only [per, tsum_mul_left] at h
  have first : ∑ i ∈ range 3, term i * x ^ i = 1 - x := by
    simp [sum_range_succ, term]
    ring
  rw [first] at h
  have ne : 1 - x ≠ 0 := (sub_pos.2 h1).ne'
  have p : 0 < 1 + x + x ^ 2 := by positivity
  have v : ∑' n, term n * x ^ n = 1 / (1 + x + x ^ 2) := by
    rw [eq_div_iff p.ne']
    refine mul_left_cancel₀ ne ?_
    linear_combination -h
  rw [← v]
  exact sm.hasSum

/-- Zeros between the terms: `b` has the terms of `a` in the same order and zeros elsewhere. -/
lemma zeros {a b : ℕ → ℂ} {φ : ℕ → ℕ} (mono : StrictMono φ) (on : ∀ n, b (φ n) = a n)
    (off : ∀ m, (∀ n, φ n ≠ m) → b m = 0) {s : ℂ}
    (h : Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 s)) :
    Tendsto (fun N => ∑ i ∈ range N, b i) atTop (𝓝 s) := by
  have key (N : ℕ) : ∃ k, ∑ i ∈ range N, b i = ∑ i ∈ range k, a i ∧ ∀ n, n < k ↔ φ n < N := by
    induction N with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨k, hs, hk⟩ := ih
      by_cases hN : ∃ m, φ m = N
      · obtain ⟨m, hm⟩ := hN
        have mk : m = k := by
          refine le_antisymm (not_lt.1 fun lt => ?_) (not_lt.1 fun lt => ?_)
          · exact lt_irrefl k ((hk k).2 (hm ▸ mono lt))
          · exact absurd ((hk m).1 lt) (by omega)
        subst mk
        refine ⟨m + 1, by rw [sum_range_succ, sum_range_succ, hs, ← hm, on], fun n => ?_⟩
        rw [Nat.lt_succ_iff, Nat.lt_succ_iff, ← hm, mono.le_iff_le]
      · refine ⟨k, ?_, fun n => ?_⟩
        · rw [sum_range_succ, hs, off N (fun n hn => hN ⟨n, hn⟩), add_zero]
        · rw [hk n]
          have : φ n ≠ N := fun hn => hN ⟨n, hn⟩
          omega
  choose k hs hk using key
  have t : Tendsto k atTop atTop := tendsto_atTop.2 fun M => by
    filter_upwards [eventually_gt_atTop (φ M)] with N hN using ((hk N M).2 hN).le
  exact (h.comp t).congr (fun N => (hs N).symm)

/-- The steps with the lamp on before the step `4^j` are `(4^j - 1) / 3`. -/
lemma before (j : ℕ) : 3 * ∑ i ∈ Ico 1 (4 ^ j), longer i = 4 ^ j - 1 ∧
    ∑ i ∈ Ico 1 (2 * 4 ^ j), longer i = ∑ i ∈ Ico 1 (4 ^ j), longer i + 4 ^ j := by
  have p (j : ℕ) : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have on (j : ℕ) : ∑ i ∈ Ico 1 (2 * 4 ^ j), longer i =
      ∑ i ∈ Ico 1 (4 ^ j), longer i + 4 ^ j := by
    rw [← sum_Ico_consecutive _ (p j) (show 4 ^ j ≤ 2 * 4 ^ j by omega)]
    have : ∑ i ∈ Ico (4 ^ j) (2 * 4 ^ j), longer i = ∑ i ∈ Ico (4 ^ j) (2 * 4 ^ j), 1 :=
      sum_congr rfl fun i hi => ite_eq_left ⟨j, mem_Ico.1 hi⟩
    rw [this, sum_const, Nat.card_Ico, show 2 * 4 ^ j - 4 ^ j = 4 ^ j by omega]
    simp
  have off (j : ℕ) : ∑ i ∈ Ico 1 (4 ^ (j + 1)), longer i = ∑ i ∈ Ico 1 (2 * 4 ^ j), longer i := by
    have e : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
    rw [← sum_Ico_consecutive _ (show 1 ≤ 2 * 4 ^ j by have := p j; omega)
      (show 2 * 4 ^ j ≤ 4 ^ (j + 1) by omega), add_eq_left]
    refine sum_eq_zero fun i hi => ite_eq_right ?_
    rintro ⟨l, h1, h2⟩
    obtain ⟨h3, h4⟩ := mem_Ico.1 hi
    rcases le_or_gt l j with le | lt
    · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) le
      omega
    · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (Nat.succ_le_of_lt lt)
      omega
  refine ⟨?_, on j⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [off, on, mul_add, ih]
    ring

lemma icc (m : ℕ) (hm : 1 ≤ m) : Icc 1 (m - 1) = Ico 1 m := by
  ext i
  simp only [mem_Icc, mem_Ico]
  omega

lemma high (j : ℕ) : 1 / 2 < average longer (2 * 4 ^ j - 1) := by
  have p : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have q : (1 : ℝ) ≤ 4 ^ j := by exact_mod_cast p
  obtain ⟨h1, h2⟩ := before j
  rw [average, icc _ (by omega), h2, Nat.cast_sub (by omega)]
  push_cast
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

lemma low (j : ℕ) : average longer (4 ^ (j + 1) - 1) = 1 / 3 := by
  have p : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have q : (1 : ℝ) ≤ 4 ^ j := by exact_mod_cast p
  have e : (4 : ℝ) ^ (j + 1) = 4 * 4 ^ j := by ring
  rw [average, icc _ (Nat.one_le_pow _ _ (by norm_num)),
    Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
  push_cast
  rw [div_eq_div_iff (by linarith) (by norm_num)]
  linarith [(before (j + 1)).1]

/-- The claim `m8`. -/
theorem certificate :
    -- the partial sums of 1 - 1 + 0 + 1 - 1 + 0 + ... are 1, 0, 0, 1, 0, 0, ...
    (∀ n : ℕ, ∑ i ∈ range (n + 1), term i = slow (n + 1)) ∧
    -- their averages go to 1/3
    Tendsto (average slow) atTop (𝓝 (1 / 3)) ∧
    -- and so does the power series
    (∀ x : ℝ, 0 ≤ x → x < 1 → HasSum (fun n => term n * x ^ n) (1 / (1 + x + x ^ 2))) ∧
    Tendsto (fun x : ℝ => ∑' n, term n * x ^ n) (𝓝[<] 1) (𝓝 (1 / 3)) ∧
    -- the rhythm for 5/7
    Tendsto (average five) atTop (𝓝 (5 / 7)) ∧
    -- zeros between the terms of a sum with a value: `φ n` is the new place of the `n`-th term
    (∀ (a b : ℕ → ℂ) (φ : ℕ → ℕ) (s : ℂ), StrictMono φ → (∀ n, b (φ n) = a n) →
      (∀ m, (∀ n, φ n ≠ m) → b m = 0) →
      Tendsto (fun N => ∑ i ∈ range N, a i) atTop (𝓝 s) →
      Tendsto (fun N => ∑ i ∈ range N, b i) atTop (𝓝 s)) ∧
    -- the rhythm whose averages have no limit
    (∀ j : ℕ, 1 / 2 < average longer (2 * 4 ^ j - 1) ∧
      average longer (4 ^ (j + 1) - 1) = 1 / 3) ∧
    ¬ ∃ l, Tendsto (average longer) atTop (𝓝 l) := by
  refine ⟨termSum, limit (C := 1) fun n => ?_, fun x => series, ?_, limit (C := 5) fun n => ?_,
    fun a b φ s mono on off => zeros mono on off, fun j => ⟨high j, low j⟩, ?_⟩
  · have h1 : n ≤ 3 * ((n + 2) / 3) := by omega
    have h2 : 3 * ((n + 2) / 3) ≤ n + 2 := by omega
    have h1' : (n : ℝ) ≤ 3 * ((n + 2) / 3 : ℕ) := by exact_mod_cast h1
    have h2' : 3 * (((n + 2) / 3 : ℕ) : ℝ) ≤ n + 2 := by exact_mod_cast h2
    rw [slowSum, abs_le]
    constructor <;> linarith
  · have c : Tendsto (fun x : ℝ => 1 / (1 + x + x ^ 2)) (𝓝[<] 1) (𝓝 (1 / 3)) := by
      have h : ContinuousAt (fun x : ℝ => 1 / (1 + x + x ^ 2)) 1 := by
        fun_prop (disch := norm_num)
      have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      norm_num at h' ⊢
      exact h'
    refine c.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with x h1 h0
    exact (series (le_of_lt h0) h1).tsum_eq.symm
  · have h1 : 5 * n ≤ 7 * (5 * (n / 7) + min (n % 7) 5) + 35 := by omega
    have h2 : 7 * (5 * (n / 7) + min (n % 7) 5) ≤ 5 * n + 35 := by omega
    have h1' : 5 * (n : ℝ) ≤ 7 * (5 * (n / 7) + min (n % 7) 5 : ℕ) + 35 := by exact_mod_cast h1
    have h2' : 7 * ((5 * (n / 7) + min (n % 7) 5 : ℕ) : ℝ) ≤ 5 * n + 35 := by exact_mod_cast h2
    rw [fiveSum, abs_le]
    constructor <;> linarith
  · rintro ⟨l, h⟩
    have g (j : ℕ) : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
    have t1 : Tendsto (fun j : ℕ => 2 * 4 ^ j - 1) atTop atTop :=
      tendsto_atTop_mono (fun j => by have := g j; dsimp; omega) tendsto_id
    have t2 : Tendsto (fun j : ℕ => 4 ^ (j + 1) - 1) atTop atTop :=
      tendsto_atTop_mono (fun j => by have := g (j + 1); dsimp; omega) tendsto_id
    have a : 1 / 2 ≤ l := ge_of_tendsto' (h.comp t1) fun j => (high j).le
    have b : l = 1 / 3 := tendsto_nhds_unique (h.comp t2)
      (tendsto_const_nhds.congr fun j => (low j).symm)
    rw [b] at a
    norm_num at a

end Arche.Developments.FadingWeights.Claim8

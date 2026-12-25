import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Laws that do not depend on the unit of time

Lists `S(1), S(2), …` are functions on `ℕ` of which only the values at `n ≥ 1` are used, and
functions of the time are functions on `ℝ` of which only the values at `t > 0` are used.
-/

namespace Arche.Lessons.Physics.Scaling

/-- `S(nk) / S(k) = S(n) / S(1)` for all `n, k ≥ 1`. -/
def SameRatios (S : ℕ → ℝ) : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → S (n * k) / S k = S n / S 1

/-! ### A law without a unit of time is a power -/

/-- The powers of a positive number stay between two positive bounds only if the number is `1`. -/
lemma eq_one_of_bounded {x B : ℝ} (hx : 0 < x) (hB : 0 < B)
    (h : ∀ m : ℕ, 1 ≤ m → B⁻¹ ≤ x ^ m ∧ x ^ m ≤ B) : x = 1 := by
  have key (y : ℝ) (hy : ∀ m : ℕ, 1 ≤ m → y ^ m ≤ B) : y ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B hlt
    have h1 := hy (m + 1) (by omega)
    have h2 : y ^ m ≤ y ^ (m + 1) := pow_le_pow_right₀ hlt.le (by omega)
    linarith
  refine le_antisymm (key x fun m hm => (h m hm).2) ?_
  have := key x⁻¹ fun m hm => by
    rw [inv_pow]; exact inv_le_of_inv_le₀ hB (h m hm).1
  exact (inv_le_one₀ hx).1 this

/-- Steps 1 and 2. A positive function `f` on the integers `≥ 1` that does not fall and turns
products into products is a power, and `2^p = f(2)`. -/
lemma power_of_mul {f : ℕ → ℝ} (h1 : f 1 = 1) (hpos : ∀ n, 1 ≤ n → 0 < f n)
    (hmono : ∀ n k, 1 ≤ n → n ≤ k → f n ≤ f k)
    (hmul : ∀ n k, 1 ≤ n → 1 ≤ k → f (n * k) = f n * f k) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ n : ℕ, 1 ≤ n → f n = (n : ℝ) ^ p := by
  have hpow (n : ℕ) (hn : 1 ≤ n) (j : ℕ) : f (n ^ j) = f n ^ j := by
    induction j with
    | zero => simp [h1]
    | succ j ih => rw [pow_succ, hmul _ _ (Nat.one_le_pow _ _ hn) hn, ih, pow_succ]
  have hf2 : 1 ≤ f 2 := h1 ▸ hmono 1 2 le_rfl (by norm_num)
  have hp2 : (2 : ℝ) ^ Real.logb 2 (f 2) = f 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hp : 0 ≤ Real.logb 2 (f 2) := Real.logb_nonneg (by norm_num) hf2
  generalize Real.logb 2 (f 2) = p at hp hp2
  refine ⟨p, hp, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn0 p
  have hfn := hpos n hn
  have hB : (0 : ℝ) < 2 ^ p := by positivity
  refine (div_eq_one_iff_eq hnp.ne').1 (eq_one_of_bounded (div_pos hfn hnp) hB fun m _ => ?_)
  -- `2^j ≤ n^m < 2^(j+1)`
  have hnm : n ^ m ≠ 0 := Nat.one_le_iff_ne_zero.1 (Nat.one_le_pow _ _ hn)
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, 2 ^ j ≤ n ^ m ∧ n ^ m < 2 ^ (j + 1) :=
    ⟨Nat.log 2 (n ^ m), Nat.pow_log_le_self 2 hnm, Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have f1 : f 2 ^ j ≤ f n ^ m := by
    rw [← hpow 2 (by norm_num), ← hpow n hn]
    exact hmono _ _ (Nat.one_le_pow _ _ (by norm_num)) lo
  have f2 : f n ^ m ≤ f 2 ^ j * f 2 := by
    rw [← pow_succ, ← hpow 2 (by norm_num), ← hpow n hn]
    exact hmono _ _ (Nat.one_le_pow _ _ hn) hi.le
  have swap (x : ℝ) (hx : 0 ≤ x) (i : ℕ) : (x ^ i) ^ p = (x ^ p) ^ i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]
  have g1 : f 2 ^ j ≤ ((n : ℝ) ^ p) ^ m := by
    rw [← hp2, ← swap 2 (by norm_num), ← swap n hn0.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast lo) hp
  have g2 : ((n : ℝ) ^ p) ^ m ≤ f 2 ^ j * f 2 := by
    rw [← pow_succ, ← hp2, ← swap 2 (by norm_num), ← swap n hn0.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi.le) hp
  have hq : 0 < ((n : ℝ) ^ p) ^ m := by positivity
  have h20 : 0 < f 2 := by linarith
  rw [hp2, div_pow]
  constructor
  · rw [le_div_iff₀ hq, inv_mul_le_iff₀ h20]
    nlinarith
  · rw [div_le_iff₀ hq]
    nlinarith

/-- The exponent is determined by the value at `2`. -/
lemma exponent_unique {c p q : ℝ} (hc : 0 < c) (h : c * (2 : ℝ) ^ q = c * 2 ^ p) : q = p := by
  have := mul_left_cancel₀ hc.ne' h
  exact (Real.rpow_right_inj (by norm_num) (by norm_num)).1 this

/-- Part (a), existence. -/
lemma list_power {S : ℕ → ℝ} (hpos : ∀ n, 1 ≤ n → 0 < S n) (hmono : ∀ n, 1 ≤ n → S n ≤ S (n + 1))
    (h : SameRatios S) : ∃ p : ℝ, 0 ≤ p ∧ ∀ n : ℕ, 1 ≤ n → S n = S 1 * (n : ℝ) ^ p := by
  have h1 := hpos 1 le_rfl
  have hle (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) : S n ≤ S k := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hmono k (hn.trans hk))
  obtain ⟨p, hp, hf⟩ := power_of_mul (f := fun n => S n / S 1) (div_self h1.ne')
    (fun n hn => div_pos (hpos n hn) h1)
    (fun n k hn hk => by have := hle n k hn hk; gcongr)
    (fun n k hn hk => by
      have hk0 := (hpos k hk).ne'
      have := h n k hn hk
      change S (n * k) / S 1 = S n / S 1 * (S k / S 1)
      rw [← this]; field_simp)
  exact ⟨p, hp, fun n hn => by rw [← hf n hn]; field_simp⟩

/-- `phys.observers.scale-free.proof`. (a) A list of positive numbers that does not fall and has
`S(nk)/S(k) = S(n)/S(1)` is `S(1) n^p` for exactly one real `p`, and `p ≥ 0`. (b) A positive function
of the positive real numbers that does not fall, and for which `s(nt)/s(t)` is the same for all
`t > 0`, for each integer `n ≥ 1`, is `s(1) t^p` for exactly one real `p`, and `p ≥ 0`. Conversely,
for `p ≥ 0` and a positive constant the powers have these properties. -/
theorem scale_free :
    (∀ S : ℕ → ℝ, (∀ n, 1 ≤ n → 0 < S n) → (∀ n, 1 ≤ n → S n ≤ S (n + 1)) → SameRatios S →
      ∃ p : ℝ, 0 ≤ p ∧ (∀ n : ℕ, 1 ≤ n → S n = S 1 * (n : ℝ) ^ p) ∧
        ∀ q : ℝ, (∀ n : ℕ, 1 ≤ n → S n = S 1 * (n : ℝ) ^ q) → q = p) ∧
    (∀ s : ℝ → ℝ, (∀ t, 0 < t → 0 < s t) → (∀ t t', 0 < t → t ≤ t' → s t ≤ s t') →
      (∀ n : ℕ, 1 ≤ n → ∀ t t', 0 < t → 0 < t' → s (n * t) / s t = s (n * t') / s t') →
      ∃ p : ℝ, 0 ≤ p ∧ (∀ t, 0 < t → s t = s 1 * t ^ p) ∧
        ∀ q : ℝ, (∀ t, 0 < t → s t = s 1 * t ^ q) → q = p) ∧
    ∀ p c : ℝ, 0 ≤ p → 0 < c →
      ((∀ n : ℕ, 1 ≤ n → 0 < c * (n : ℝ) ^ p) ∧
        (∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ p ≤ c * ((n + 1 : ℕ) : ℝ) ^ p) ∧
        SameRatios fun n => c * (n : ℝ) ^ p) ∧
      (∀ t : ℝ, 0 < t → 0 < c * t ^ p) ∧
      (∀ t t' : ℝ, 0 < t → t ≤ t' → c * t ^ p ≤ c * t' ^ p) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ t t' : ℝ, 0 < t → 0 < t' →
        c * (n * t) ^ p / (c * t ^ p) = c * (n * t') ^ p / (c * t' ^ p) := by
  refine ⟨fun S hpos hmono h => ?_, fun s hpos hmono h => ?_, fun p c hp hc => ?_⟩
  · obtain ⟨p, hp, hS⟩ := list_power hpos hmono h
    refine ⟨p, hp, hS, fun q hq => exponent_unique (hpos 1 le_rfl) ?_⟩
    have h1 := hS 2 (by norm_num)
    have h2 := hq 2 (by norm_num)
    push_cast at h1 h2
    rw [← h1, ← h2]
  · have hs1 := hpos 1 one_pos
    -- Step 3
    obtain ⟨p, hp, hS⟩ := list_power (S := fun n => s n)
      (fun n hn => hpos _ (by exact_mod_cast hn))
      (fun n hn => hmono _ _ (by exact_mod_cast hn) (by push_cast; linarith))
      (fun n k hn hk => by
        have := h n hn k 1 (by exact_mod_cast hk) one_pos
        simpa using this)
    simp only [Nat.cast_one] at hS
    have hn (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 < t) : s (n * t) = (n : ℝ) ^ p * s t := by
      have h' := h n hn t 1 ht one_pos
      rw [mul_one, hS n hn, mul_div_cancel_left₀ _ hs1.ne', div_eq_iff (hpos t ht).ne'] at h'
      exact h'
    have hfrac (k n : ℕ) (hk : 1 ≤ k) (hn' : 1 ≤ n) :
        s ((k : ℝ) / n) = s 1 * ((k : ℝ) / n) ^ p := by
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
      have e := hn n hn' (k / n) (by positivity)
      rw [mul_div_cancel₀ _ hn0.ne', hS k hk] at e
      have : 0 < (n : ℝ) ^ p := by positivity
      rw [Real.div_rpow hk0.le hn0.le]
      field_simp
      linarith
    have hrat (x : ℚ) (hx : (0 : ℝ) < x) : s x = s 1 * (x : ℝ) ^ p := by
      have hx' : 0 < x := by exact_mod_cast hx
      have hnum : 0 < x.num := Rat.num_pos.2 hx'
      have e : (x : ℝ) = (x.num.toNat : ℝ) / x.den := by
        have h1 : ((x.num.toNat : ℤ) : ℝ) = (x.num : ℝ) := by rw [Int.toNat_of_nonneg hnum.le]
        rw [Int.cast_natCast] at h1
        rw [h1]; exact Rat.cast_def x
      rw [e]
      exact hfrac _ _ (by omega) x.pos
    -- Step 4
    have hall (t : ℝ) (ht : 0 < t) : s t = s 1 * t ^ p := by
      have hcont : ContinuousAt (fun x : ℝ => s 1 * x ^ p) t :=
        (Real.continuousAt_rpow_const t p (Or.inl ht.ne')).const_mul _
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_lt_const hlt)
        obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show t < t + ε by linarith)
        have h1 := hb (y := (y : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        have h2 := hmono t y ht hy1.le
        rw [hrat y (ht.trans hy1)] at h2
        linarith
      · by_contra hlt
        push Not at hlt
        obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_const_lt hlt)
        obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show max 0 (t - ε) < t from max_lt ht (by linarith))
        have hx0 : (0 : ℝ) < x := (le_max_left _ _).trans_lt hx1
        have hx3 : t - ε < x := (le_max_right _ _).trans_lt hx1
        have h1 := hb (y := (x : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        have h2 := hmono x t hx0 hx2.le
        rw [hrat x hx0] at h2
        linarith
    exact ⟨p, hp, hall, fun q hq => exponent_unique hs1
      ((hq 2 (by norm_num)).symm.trans (hall 2 (by norm_num)))⟩
  · -- Step 5
    have ratio (n t : ℝ) (hn : 0 < n) (ht : 0 < t) : c * (n * t) ^ p / (c * t ^ p) = n ^ p := by
      have : 0 < t ^ p := by positivity
      rw [Real.mul_rpow hn.le ht.le]; field_simp
    have grow (t t' : ℝ) (ht : 0 < t) (htt : t ≤ t') : c * t ^ p ≤ c * t' ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htt hp) hc.le
    refine ⟨⟨fun n hn => ?_, fun n hn => ?_, fun n k hn hk => ?_⟩, fun t ht => by positivity, grow,
      fun n hn t t' ht ht' => ?_⟩
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    · exact grow _ _ (by exact_mod_cast hn) (by push_cast; linarith)
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have e := ratio n 1 hn0 one_pos
      rw [mul_one] at e
      simp only [Nat.cast_mul, Nat.cast_one]
      rw [ratio n k hn0 hk0, e]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [ratio n t hn0 ht, ratio n t' hn0 ht']

/-! ### Which progressions survive a change of the unit of time? -/

/-- `S(n) = d₁ + ⋯ + d_n`. -/
def total (d : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, d i

lemma total_one (d : ℕ → ℝ) : total d 1 = d 1 := by simp [total]

lemma total_succ (d : ℕ → ℝ) (n : ℕ) : total d (n + 1) = total d n + d (n + 1) :=
  Finset.sum_Icc_succ_top (by omega) _

lemma total_pos {d : ℕ → ℝ} (hd : ∀ n, 1 ≤ n → 0 < d n) {n : ℕ} (hn : 1 ≤ n) : 0 < total d n :=
  Finset.sum_pos (fun i hi => hd i (Finset.mem_Icc.1 hi).1) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩

/-- Step 1. `S(4) S(1) = S(2)²`. -/
lemma twice_two {d : ℕ → ℝ} (hd : ∀ n, 1 ≤ n → 0 < d n) (h : SameRatios (total d)) :
    (d 1 + d 2 + d 3 + d 4) * d 1 = (d 1 + d 2) ^ 2 := by
  have h22 := h 2 2 (by norm_num) (by norm_num)
  rw [div_eq_div_iff (total_pos hd (by norm_num)).ne' (total_pos hd le_rfl).ne'] at h22
  have t2 : total d 2 = d 1 + d 2 := by rw [total_succ d 1, total_one]
  have t4 : total d (2 * 2) = d 1 + d 2 + d 3 + d 4 := by
    rw [show 2 * 2 = 2 + 1 + 1 from rfl, total_succ, total_succ, t2]
  rw [t4, t2, total_one] at h22
  linarith

/-- Step 4. The sums of `n^p - (n-1)^p` are the powers `n^p`: the terms cancel in pairs. -/
lemma total_power {p : ℝ} (hp : 0 < p) (n : ℕ) :
    total (fun n => (n : ℝ) ^ p - ((n : ℝ) - 1) ^ p) n = (n : ℝ) ^ p := by
  induction n with
  | zero => simp [total, Real.zero_rpow hp.ne']
  | succ n ih => rw [total_succ, ih]; push_cast; ring_nf

lemma power_pos_diff {p : ℝ} (hp : 0 < p) (n : ℕ) (hn : 1 ≤ n) :
    0 < (n : ℝ) ^ p - ((n : ℝ) - 1) ^ p := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact sub_pos.2 (Real.rpow_lt_rpow (by linarith) (by linarith) hp)

lemma power_sameRatios {p : ℝ} (hp : 0 < p) :
    SameRatios (total fun n => (n : ℝ) ^ p - ((n : ℝ) - 1) ^ p) := by
  intro n k _ hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have : 0 < (k : ℝ) ^ p := by positivity
  simp only [total_power hp, Nat.cast_mul, Nat.cast_one, Real.one_rpow]
  rw [Real.mul_rpow (Nat.cast_nonneg n) hk0.le]
  field_simp

/-- `phys.observers.odd-numbers.proof`. Let `d₁, d₂, …` be positive and let the sums satisfy
`S(nk)/S(k) = S(n)/S(1)`. (a) If `d_n = a + (n-1)x`, then `x = 0` or `x = 2a`, so all `d_n = a`, or
all `d_n = (2n-1)a`. (b) If `d_n = a q^(n-1)`, then `q = 1`. (c) The progressions `1, 1, 1, …` and
`1, 3, 5, …` are positive and have the property, and so has `n^p - (n-1)^p` for every real `p > 0`. -/
theorem odd_numbers :
    (∀ (d : ℕ → ℝ) (a x : ℝ), (∀ n, 1 ≤ n → 0 < d n) → SameRatios (total d) →
      (∀ n : ℕ, 1 ≤ n → d n = a + ((n : ℝ) - 1) * x) →
      (x = 0 ∨ x = 2 * a) ∧
        ((∀ n : ℕ, 1 ≤ n → d n = a * 1) ∨ ∀ n : ℕ, 1 ≤ n → d n = a * (2 * n - 1))) ∧
    (∀ (d : ℕ → ℝ) (a q : ℝ), (∀ n, 1 ≤ n → 0 < d n) → SameRatios (total d) →
      (∀ n : ℕ, 1 ≤ n → d n = a * q ^ (n - 1)) → q = 1) ∧
    SameRatios (total fun _ => 1) ∧
    ((∀ n : ℕ, 1 ≤ n → (0 : ℝ) < 2 * n - 1) ∧ SameRatios (total fun n => 2 * n - 1)) ∧
    ∀ p : ℝ, 0 < p → (∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ p - ((n : ℝ) - 1) ^ p) ∧
      SameRatios (total fun n => (n : ℝ) ^ p - ((n : ℝ) - 1) ^ p) := by
  refine ⟨fun d a x hd h hdn => ?_, fun d a q hd h hdn => ?_, ?_, ⟨fun n hn => ?_, ?_⟩,
    fun p hp => ⟨power_pos_diff hp, power_sameRatios hp⟩⟩
  · -- Step 2
    have e := twice_two hd h
    rw [hdn 1 (by norm_num), hdn 2 (by norm_num), hdn 3 (by norm_num), hdn 4 (by norm_num)] at e
    push_cast at e
    have hx : x * (x - 2 * a) = 0 := by linear_combination -e
    have hx' : x = 0 ∨ x = 2 * a := (mul_eq_zero.1 hx).imp id sub_eq_zero.1
    refine ⟨hx', hx'.imp (fun h0 n hn => ?_) fun h0 n hn => ?_⟩ <;> rw [hdn n hn, h0] <;> ring
  · -- Step 3
    have e := twice_two hd h
    have p1 := hd 1 le_rfl
    have p2 := hd 2 (by norm_num)
    rw [hdn 1 (by norm_num)] at p1
    rw [hdn 2 (by norm_num)] at p2
    rw [hdn 1 (by norm_num), hdn 2 (by norm_num), hdn 3 (by norm_num), hdn 4 (by norm_num)] at e
    norm_num at e p1 p2
    have hq : 0 < q := pos_of_mul_pos_right p2 p1.le
    have e1 : 1 + q + q ^ 2 + q ^ 3 = (1 + q) ^ 2 :=
      mul_left_cancel₀ (pow_pos p1 2).ne' (by linear_combination e)
    have e2 : 1 + q ^ 2 = 1 + q :=
      mul_left_cancel₀ (show 1 + q ≠ 0 by positivity) (by linear_combination e1)
    exact mul_left_cancel₀ hq.ne' (by linear_combination e2)
  · have := power_sameRatios one_pos
    simpa using this
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have := power_sameRatios (p := 2) (by norm_num)
    convert this using 3 with n
    norm_num
    ring

/-- `phys.observers.false-only-odd.witness`: for `d_n = n³ - (n-1)³`, that is `1, 7, 19, 37, …`,
the numbers grow, `S(n) = n³` and `S(nk)/S(k) = n³ = S(n)/S(1)`, but `d₂ = 7 ≠ 3`. So the claim is
false. Joined in pairs the first distances are `8` and `56`, and `8 : 56 = 1 : 7`. -/
theorem not_only_odd :
    (∃ d : ℕ → ℝ, (∀ n : ℕ, d n = (n : ℝ) ^ 3 - ((n : ℝ) - 1) ^ 3) ∧
      (d 1 = 1 ∧ d 2 = 7 ∧ d 3 = 19 ∧ d 4 = 37) ∧
      (∀ n : ℕ, 1 ≤ n → d (n + 1) - d n = 6 * n ∧ d n < d (n + 1)) ∧
      (∀ n, 1 ≤ n → 0 < d n) ∧ (∀ n : ℕ, total d n = (n : ℝ) ^ 3) ∧
      (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
        total d (n * k) / total d k = (n : ℝ) ^ 3 ∧ (n : ℝ) ^ 3 = total d n / total d 1) ∧
      d 2 ≠ 2 * (2 : ℕ) - 1 ∧
      d 1 + d 2 = 8 ∧ d 3 + d 4 = 56 ∧ (8 : ℝ) / 56 = 1 / 7) ∧
    ¬∀ d : ℕ → ℝ, (∀ n, 1 ≤ n → 0 < d n) → (∀ n, 1 ≤ n → d n < d (n + 1)) → d 1 = 1 →
      SameRatios (total d) → ∀ n : ℕ, 1 ≤ n → d n = 2 * n - 1 := by
  let d : ℕ → ℝ := fun n => (n : ℝ) ^ 3 - ((n : ℝ) - 1) ^ 3
  have hstep (n : ℕ) : d (n + 1) - d n = 6 * n := by simp only [d]; push_cast; ring
  have hgrow (n : ℕ) (hn : 1 ≤ n) : d n < d (n + 1) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hstep n]
  have hpos (n : ℕ) (hn : 1 ≤ n) : 0 < d n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [d]; nlinarith
  have hS (n : ℕ) : total d n = (n : ℝ) ^ 3 := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total_succ, ih]; simp only [d]; push_cast; ring
  have hratio (n k : ℕ) (_ : 1 ≤ n) (hk : 1 ≤ k) :
      total d (n * k) / total d k = (n : ℝ) ^ 3 ∧ (n : ℝ) ^ 3 = total d n / total d 1 := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [hS, hS, hS, hS]
    push_cast
    constructor <;> field_simp
  have h2 : d 2 ≠ 2 * (2 : ℕ) - 1 := by norm_num [d]
  refine ⟨⟨d, fun _ => rfl, by norm_num [d], fun n hn => ⟨hstep n, hgrow n hn⟩, hpos, hS, hratio, h2,
    by norm_num [d], by norm_num [d], by norm_num⟩, fun h => h2 ?_⟩
  exact h d hpos hgrow (by norm_num [d])
    (fun n k hn hk => (hratio n k hn hk).1.trans (hratio n k hn hk).2) 2 (by norm_num)

end Arche.Lessons.Physics.Scaling

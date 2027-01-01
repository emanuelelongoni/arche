import Arche.Drills.Items.OverTheEdge
import Arche.Lessons.SecondProofs.Rearrangement
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.ana.series.rearrangement.the-head-start`. The terms of
a sum without end are `a 1, a 2, a 3, …`; the number `a 0` plays no part. The partial sum `S a n`,
`ValueIs`, `HasValue` and `PassesEveryBound` are those of the drills `OverTheEdge`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.TheHeadStart

open Filter Topology Finset
open Arche.Drills.Items.OverTheEdge (S ValueIs HasValue PassesEveryBound S_succ S_eq hasValue_iff
  passes_iff powers harmonic_passes passes_of_le)

/-- The terms `b 1, -b 2, b 3, -b 4, …`. -/
def signed (b : ℕ → ℝ) (n : ℕ) : ℝ := (-1) ^ (n + 1) * b n

theorem S_signed (b : ℕ → ℝ) :
    S (signed b) = fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * b (i + 1) := by
  funext n
  rw [S_eq]
  exact sum_congr rfl fun i _ => by rw [signed, pow_add (-1 : ℝ) i 2]; norm_num

theorem shift_antitone {b : ℕ → ℝ} (hd : ∀ n ≥ 1, b (n + 1) ≤ b n) :
    Antitone fun i => b (i + 1) :=
  antitone_nat_of_succ_le fun i => hd (i + 1) (by omega)

/-- Signs that change, sizes that never rise and go to 0: there is a value. -/
theorem signed_hasValue {b : ℕ → ℝ} (hd : ∀ n ≥ 1, b (n + 1) ≤ b n)
    (h0 : Tendsto b atTop (𝓝 0)) : HasValue (signed b) := by
  obtain ⟨s, hs⟩ := (shift_antitone hd).tendsto_alternating_series_of_tendsto_zero
    ((tendsto_add_atTop_iff_nat 1).2 h0)
  exact ⟨s, by unfold ValueIs; rw [S_signed]; exact hs⟩

/-- The same, when the first sign is a minus. -/
theorem minus_hasValue {b : ℕ → ℝ} (hd : ∀ n ≥ 1, b (n + 1) ≤ b n)
    (h0 : Tendsto b atTop (𝓝 0)) : HasValue fun n => (-1) ^ n * b n := by
  obtain ⟨s, hs⟩ := signed_hasValue hd h0
  refine ⟨-s, hs.neg.congr fun n => ?_⟩
  rw [S, S, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [signed, pow_succ]; ring

/-- If a sum has a value, its terms go to 0. -/
theorem terms_zero {a : ℕ → ℝ} (h : HasValue a) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := h
  have := ((tendsto_add_atTop_iff_nat 1).2 hs).sub hs
  rw [sub_self] at this
  exact (tendsto_add_atTop_iff_nat 1).1 (this.congr fun n => by rw [S_succ]; ring)

/-- If the partial sums with an even number of terms converge and the terms go to 0, the sum has a
value. -/
theorem of_even {a : ℕ → ℝ} {s : ℝ} (h : Tendsto (fun m => S a (2 * m)) atTop (𝓝 s))
    (h0 : Tendsto a atTop (𝓝 0)) : ValueIs a s := by
  have half : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop (2 * m)).mono fun n hn => by omega
  have rest : Tendsto (fun n : ℕ => if n % 2 = 1 then a n else 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_norm_zero.comp h0)
    rw [Function.comp_apply]
    split_ifs
    · exact le_rfl
    · simp
  have := (h.comp half).add rest
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [Function.comp_apply]
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [e, show 2 * (n / 2) = n by omega]; simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [e, show (2 * m + 1) / 2 = m by omega, S_succ]; simp

theorem inv_zero : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

theorem inv_sqrt_zero : Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem inv_sqrt_falls (n : ℕ) (hn : n ≥ 1) : 1 / √((n + 1 : ℕ) : ℝ) ≤ 1 / √(n : ℝ) := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 this)
    (Real.sqrt_le_sqrt (by push_cast; linarith))

/-- The sum of all `(-1)^n/√n` has a value. -/
theorem sqrt_hasValue : HasValue fun n => (-1) ^ n * (1 / √(n : ℝ)) :=
  minus_hasValue (b := fun n => 1 / √(n : ℝ)) inv_sqrt_falls inv_sqrt_zero

/-- The terms `1, 1/2, -1/3, -1/4, 1/5, 1/6, -1/7, -1/8, …`. -/
noncomputable def twoAndTwo (n : ℕ) : ℝ := (-1) ^ ((n - 1) / 2) / n

/-- Two neighbours of these together, without the sign: `1 + 1/2, 1/3 + 1/4, 1/5 + 1/6, …`. -/
noncomputable def pair (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) - 1) + 1 / (2 * (k : ℝ))

/-- `three-conditions`: the first and the fourth sum have a value, the second and the third have
none. The reasons of the explanation and the notes follow. -/
theorem three_conditions :
    HasValue (fun n => (-1) ^ n * (1 / √(n : ℝ))) ∧
    ¬ HasValue (fun n => (-1) ^ n) ∧
    ¬ HasValue (fun n => (-1) ^ n * (1 + 1 / (n : ℝ))) ∧
    HasValue twoAndTwo ∧
    -- `twoAndTwo` is the fourth sum of the question
    (∀ k : ℕ, twoAndTwo (4 * k + 1) = 1 / (4 * (k : ℝ) + 1) ∧
      twoAndTwo (4 * k + 2) = 1 / (4 * (k : ℝ) + 2) ∧
      twoAndTwo (4 * k + 3) = -(1 / (4 * (k : ℝ) + 3)) ∧
      twoAndTwo (4 * k + 4) = -(1 / (4 * (k : ℝ) + 4))) ∧
    -- the three conditions together are enough
    (∀ b : ℕ → ℝ, (∀ n ≥ 1, b (n + 1) ≤ b n) → Tendsto b atTop (𝓝 0) →
      HasValue (signed b) ∧ HasValue fun n => (-1) ^ n * b n) ∧
    -- they hold in the first sum
    ((∀ n ≥ 1, 1 / √((n + 1 : ℕ) : ℝ) ≤ 1 / √(n : ℝ)) ∧
      Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0)) ∧
    -- and in the fourth for the pairs of neighbours, while the single terms go to 0
    (∀ m, S twoAndTwo (2 * m) = S (signed pair) m) ∧
    (∀ k ≥ 1, pair (k + 1) ≤ pair k) ∧ Tendsto pair atTop (𝓝 0) ∧
    Tendsto twoAndTwo atTop (𝓝 0) ∧
    -- in the second the partial sums are `-1, 0, -1, 0, …`
    (∀ m, S (fun n => (-1) ^ n) (2 * m) = 0 ∧ S (fun n => (-1) ^ n) (2 * m + 1) = -1) ∧
    -- in the third the sizes fall, but to 1
    (∀ n : ℕ, 1 ≤ n → 1 + 1 / ((n + 1 : ℕ) : ℝ) < 1 + 1 / (n : ℝ)) ∧
    Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) ∧
    -- in both the terms do not go to 0
    ¬ Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
  have sizes : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using inv_zero.const_add 1
  have n2 : ¬ Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 0) := by
    intro h
    have := h.abs
    simp only [abs_pow, abs_neg, abs_one, one_pow, abs_zero] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)
  have n3 : ¬ Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
    intro h
    have := h.abs
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_zero, one_mul] at this
    have e : (fun n : ℕ => |1 + 1 / (n : ℝ)|) = fun n : ℕ => 1 + 1 / (n : ℝ) :=
      funext fun n => abs_of_nonneg (by positivity)
    rw [e] at this
    exact one_ne_zero (tendsto_nhds_unique sizes this)
  have pairs : ∀ m, S twoAndTwo (2 * m) = S (signed pair) m := by
    intro m
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, S_succ, S_succ, S_succ, ih, twoAndTwo,
        twoAndTwo, signed, pair, show (2 * m + 1 - 1) / 2 = m by omega,
        show (2 * m + 1 + 1 - 1) / 2 = m by omega, pow_add (-1 : ℝ) m 2]
      push_cast
      rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * m + 1 by ring,
        show 2 * (m : ℝ) + 1 + 1 = 2 * (m + 1) by ring]
      ring
  have falls : ∀ k ≥ 1, pair (k + 1) ≤ pair k := by
    intro k hk
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold pair
    push_cast
    exact add_le_add (one_div_le_one_div_of_le (by linarith) (by linarith))
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  have two : Tendsto (fun k : ℕ => 2 * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have pz : Tendsto pair atTop (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1 : ℝ) two)
    have h2 := tendsto_inv_atTop_zero.comp two
    have := h1.add h2
    rw [add_zero] at this
    exact this.congr fun k => by simp [pair, sub_eq_add_neg]
  have tz : Tendsto twoAndTwo atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) inv_zero
    rw [twoAndTwo, norm_div, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast]
  refine ⟨sqrt_hasValue, fun h => n2 (terms_zero h), fun h => n3 (terms_zero h), ?_, ?_,
    fun b h1 h2 => ⟨signed_hasValue h1 h2, minus_hasValue h1 h2⟩, ⟨inv_sqrt_falls, inv_sqrt_zero⟩,
    pairs, falls, pz, tz, ?_, ?_, sizes, n2, n3⟩
  · obtain ⟨s, hs⟩ := signed_hasValue falls pz
    exact ⟨s, of_even (hs.congr fun m => (pairs m).symm) tz⟩
  · intro k
    have e : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    unfold twoAndTwo
    rw [show (4 * k + 1 - 1) / 2 = 2 * k by omega, show (4 * k + 2 - 1) / 2 = 2 * k by omega,
      show (4 * k + 3 - 1) / 2 = 2 * k + 1 by omega, show (4 * k + 4 - 1) / 2 = 2 * k + 1 by omega,
      pow_succ, e]
    push_cast
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> ring
  · intro m
    have : S (fun n => (-1) ^ n) (2 * m) = 0 := by
      induction m with
      | zero => simp [S]
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, S_succ, S_succ, ih]
        ring
    refine ⟨this, ?_⟩
    rw [S_succ, this, pow_succ, pow_mul]
    norm_num
  · intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := one_div_lt_one_div_of_lt this (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
    linarith

/-- `on-which-side`: always `S₇ > S`, never `S₈ > S`, always `S₇ - S < b₈`; and `S = b₁/2` fails for
`b_n = 1/2^n`. Because the sizes fall strictly, all partial sums with an even number of terms are too small, those with an
odd number too large, and the distance to the value is less than the next step. -/
theorem on_which_side :
    (∀ b : ℕ → ℝ, (∀ n ≥ 1, b (n + 1) < b n) → Tendsto b atTop (𝓝 0) →
      HasValue (signed b) ∧ ∀ s, ValueIs (signed b) s →
        S (signed b) 7 > s ∧ ¬ S (signed b) 8 > s ∧ S (signed b) 7 - s < b 8 ∧
        -- the reasons
        S (signed b) 8 < s ∧
        (∀ k, S (signed b) (2 * k) < s ∧ s < S (signed b) (2 * k + 1)) ∧
        (∀ n, |S (signed b) n - s| < b (n + 1))) ∧
    -- the last option is not always true
    ((∀ n ≥ 1, 1 / (2 : ℝ) ^ (n + 1) < 1 / 2 ^ n) ∧
      Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) ∧
      ValueIs (signed fun n => 1 / (2 : ℝ) ^ n) (1 / 3) ∧
      (1 / (2 : ℝ) ^ 1) / 2 = 1 / 4 ∧ (1 / 3 : ℝ) ≠ (1 / (2 : ℝ) ^ 1) / 2) := by
  refine ⟨fun b hd h0 => ⟨signed_hasValue (fun n hn => (hd n hn).le) h0, fun s hs => ?_⟩, ?_⟩
  · have anti := shift_antitone fun n hn => (hd n hn).le
    have hs' := hs
    unfold ValueIs at hs'
    rw [S_signed] at hs'
    have lo (k : ℕ) : S (signed b) (2 * k) ≤ s := by
      rw [S_signed]; exact anti.alternating_series_le_tendsto hs' k
    have hi (k : ℕ) : s ≤ S (signed b) (2 * k + 1) := by
      rw [S_signed]; exact anti.tendsto_le_alternating_series hs' k
    have odd (k : ℕ) : S (signed b) (2 * k + 1) = S (signed b) (2 * k) + b (2 * k + 1) := by
      rw [S_succ, signed, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
    have even (k : ℕ) : S (signed b) (2 * (k + 1)) = S (signed b) (2 * k + 1) - b (2 * k + 2) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, S_succ, signed,
        show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul]; norm_num; ring
    have both (k : ℕ) : S (signed b) (2 * k) < s ∧ s < S (signed b) (2 * k + 1) := by
      have h1 := hd (2 * k + 1) (by omega)
      have h2 := hd (2 * k + 2) (by omega)
      have o := odd (k + 1)
      rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring] at o
      have l := lo (k + 1)
      have u := hi (k + 1)
      rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring] at u
      constructor <;> linarith [odd k, even k]
    have dist (n : ℕ) : |S (signed b) n - s| < b (n + 1) := by
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [abs_lt]; constructor <;> linarith [both k, odd k, (both k).1, (both k).2]
      · rw [abs_lt]; constructor <;> linarith [even k, (both k).2, (both (k + 1)).1]
    exact ⟨(both 3).2, not_lt.2 (both 4).1.le, (le_abs_self _).trans_lt (dist 7), (both 4).1, both,
      dist⟩
  · refine ⟨fun n _ => ?_, ?_, ?_, by norm_num, by norm_num⟩
    · exact one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n))
    · simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)
    · have e (n : ℕ) : S (signed fun n => 1 / (2 : ℝ) ^ n) n = 1 / 3 - 1 / 3 * (-1 / 2) ^ n := by
        induction n with
        | zero => simp [S]
        | succ n ih =>
          rw [S_succ, ih, signed, div_pow, div_pow, pow_succ, pow_succ, pow_succ]
          field_simp
          ring
      have := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (-1 / 2 : ℝ))
        (by norm_num [abs_lt])).const_mul (1 / 3)).const_sub (1 / 3)
      rw [mul_zero, sub_zero] at this
      exact this.congr fun n => (e n).symm

/-- A new order of the places `1, 2, 3, …`: at the place `n` stands the term with the number `σ n`,
and every number occurs exactly once. -/
def IsOrder (σ : ℕ → ℕ) : Prop := Set.BijOn σ (Set.Ici 1) (Set.Ici 1)

/-- The sum has the same value in every order of its terms. -/
def SameInEveryOrder (a : ℕ → ℝ) : Prop :=
  ∃ s, ∀ σ, IsOrder σ → ValueIs (fun n => a (σ n)) s

theorem IsOrder.perm {σ : ℕ → ℕ} (h : IsOrder σ) :
    ∃ τ : Equiv.Perm ℕ, ∀ i, σ (i + 1) = τ i + 1 := by
  have pos (i : ℕ) : 1 ≤ σ (i + 1) := h.mapsTo (Set.mem_Ici.2 (by omega))
  refine ⟨Equiv.ofBijective (fun i => σ (i + 1) - 1) ⟨fun i j e => ?_, fun j => ?_⟩, fun i => ?_⟩
  · have e' : σ (i + 1) = σ (j + 1) := by
      have := pos i; have := pos j; simp only at e; omega
    have := h.injOn (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) e'
    omega
  · obtain ⟨n, hn, e⟩ := h.surjOn (Set.mem_Ici.2 (by omega : 1 ≤ j + 1))
    refine ⟨n - 1, ?_⟩
    have : n - 1 + 1 = n := Nat.sub_add_cancel hn
    change σ (n - 1 + 1) - 1 = j
    rw [this, e, Nat.add_sub_cancel]
  · have := pos i
    change σ (i + 1) = σ (i + 1) - 1 + 1
    omega

theorem isOrder_of_perm (τ : Equiv.Perm ℕ) : IsOrder fun n => τ (n - 1) + 1 := by
  refine ⟨fun n _ => Set.mem_Ici.2 (Nat.le_add_left 1 _), fun m hm n hn e => ?_, fun j hj => ?_⟩
  · have := τ.injective (Nat.succ_injective e)
    rw [Set.mem_Ici] at hm hn
    omega
  · rw [Set.mem_Ici] at hj
    refine ⟨τ.symm (j - 1) + 1, Set.mem_Ici.2 (by omega), ?_⟩
    simp only [Nat.add_sub_cancel, Equiv.apply_symm_apply]
    omega

/-- If the sizes have a finite sum, no order changes the value. -/
theorem same_of_abs {a : ℕ → ℝ} (h : HasValue fun n => |a n|) : SameInEveryOrder a := by
  rw [hasValue_iff fun _ _ => abs_nonneg _] at h
  have h' : Summable fun i => a (i + 1) := h.of_abs
  refine ⟨∑' i, a (i + 1), fun σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := hσ.perm
  have := (τ.hasSum_iff.2 h'.hasSum).tendsto_sum_nat
  refine this.congr fun n => ?_
  rw [S_eq]
  exact sum_congr rfl fun i _ => by rw [hτ, Function.comp_apply]

/-- If there is a value and the sizes have no finite sum, every number is the value of some
order. -/
theorem every_value {a : ℕ → ℝ} (h : HasValue a) (hn : ¬ HasValue fun n => |a n|) (x : ℝ) :
    ∃ σ, IsOrder σ ∧ ValueIs (fun n => a (σ n)) x := by
  rw [hasValue_iff fun _ _ => abs_nonneg _] at hn
  obtain ⟨s, hs⟩ := h
  obtain ⟨τ, hτ⟩ := (Arche.Lessons.SecondProofs.Rearrangement.rearrangement
    (fun i => a (i + 1)) ⟨s, hs.congr fun n => S_eq a n⟩ hn).1 x
  exact ⟨_, isOrder_of_perm τ, hτ.congr fun n => by rw [S_eq]; rfl⟩

theorem not_same {a : ℕ → ℝ} (h : ∀ x : ℝ, ∃ σ, IsOrder σ ∧ ValueIs (fun n => a (σ n)) x) :
    ¬ SameInEveryOrder a := by
  rintro ⟨s, hs⟩
  obtain ⟨σ, h1, h2⟩ := h (s + 1)
  linarith [tendsto_nhds_unique h2 (hs σ h1)]

/-- `same-in-every-order`: the first and the third sum have the same value in every order. The
second and the fourth have a value as they stand, but every number is the value of some order of
their terms. The reasons follow. -/
theorem same_in_every_order :
    SameInEveryOrder (fun n => (-1) ^ n / (n : ℝ) ^ 2) ∧
    ¬ SameInEveryOrder (fun n => (-1) ^ n / √(n : ℝ)) ∧
    SameInEveryOrder (fun n => (-1 / 2) ^ n) ∧
    ¬ SameInEveryOrder (fun n => (-1) ^ n / ((n : ℝ) + 5)) ∧
    -- the sizes
    (∀ n : ℕ, |(-1) ^ n / (n : ℝ) ^ 2| = 1 / (n : ℝ) ^ 2 ∧
      |(-1) ^ n / √(n : ℝ)| = 1 / √(n : ℝ) ∧ |(-1 / 2 : ℝ) ^ n| = 1 / 2 ^ n ∧
      |(-1) ^ n / ((n : ℝ) + 5)| = 1 / ((n : ℝ) + 5)) ∧
    -- in the first and the third they have a finite sum, in the others they pass every bound
    HasValue (fun n => 1 / (n : ℝ) ^ 2) ∧ PassesEveryBound (fun n => 1 / √(n : ℝ)) ∧
    HasValue (fun n => 1 / (2 : ℝ) ^ n) ∧ PassesEveryBound (fun n => 1 / ((n : ℝ) + 5)) ∧
    -- the second and the fourth have a value, and every number is the value of some order
    HasValue (fun n => (-1) ^ n / √(n : ℝ)) ∧ HasValue (fun n => (-1) ^ n / ((n : ℝ) + 5)) ∧
    (∀ x : ℝ, ∃ σ, IsOrder σ ∧ ValueIs (fun n => (-1) ^ σ n / √(σ n : ℝ)) x) ∧
    (∀ x : ℝ, ∃ σ, IsOrder σ ∧ ValueIs (fun n => (-1) ^ σ n / ((σ n : ℝ) + 5)) x) ∧
    -- the rule: if the sizes have a finite sum, no order can change the value
    (∀ a : ℕ → ℝ, HasValue (fun n => |a n|) → SameInEveryOrder a) := by
  have e1 (n : ℕ) : |(-1) ^ n / (n : ℝ) ^ 2| = 1 / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
  have e2 (n : ℕ) : |(-1) ^ n / √(n : ℝ)| = 1 / √(n : ℝ) := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
  have e3 (n : ℕ) : |(-1 / 2 : ℝ) ^ n| = 1 / 2 ^ n := by
    rw [abs_pow, abs_div, abs_neg, abs_one, abs_two, div_pow, one_pow]
  have e4 (n : ℕ) : |(-1) ^ n / ((n : ℝ) + 5)| = 1 / ((n : ℝ) + 5) := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
  have s1 : HasValue fun n => 1 / (n : ℝ) ^ 2 := by
    have := (powers 2).2 (by norm_num)
    simpa using this
  have s3 : HasValue fun n => 1 / (2 : ℝ) ^ n := by
    rw [hasValue_iff fun n _ => by positivity]
    have := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num))
    simpa using this
  have s2 : PassesEveryBound fun n => 1 / √(n : ℝ) :=
    OverTheEdge.which_have_a_value.2.2.2.2.1
  have s4 : PassesEveryBound fun n => 1 / ((n : ℝ) + 5) := by
    refine passes_of_le (c := 1 / 6) (by norm_num) (fun n hn => ?_) harmonic_passes
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have v2 : HasValue fun n => (-1) ^ n / √(n : ℝ) := by
    simpa only [mul_one_div] using sqrt_hasValue
  have v4 : HasValue fun n => (-1) ^ n / ((n : ℝ) + 5) := by
    have := minus_hasValue (b := fun n => 1 / ((n : ℝ) + 5)) (fun n _ => by
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)) (by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    simpa only [mul_one_div] using this
  have r2 := every_value v2 (by
    simp only [e2]; exact (passes_iff fun n _ => by positivity).1 s2)
  have r4 := every_value v4 (by
    simp only [e4]; exact (passes_iff fun n _ => by positivity).1 s4)
  exact ⟨same_of_abs (by simpa only [e1] using s1), not_same r2,
    same_of_abs (by simpa only [e3] using s3), not_same r4, fun n => ⟨e1 n, e2 n, e3 n, e4 n⟩,
    s1, s2, s3, s4, v2, v4, r2, r4, fun a => same_of_abs⟩

/-- What one knows after some terms: their sum, and how many positive and how many negative terms
have been taken. -/
structure State where
  /-- the sum so far -/
  sum : ℚ
  /-- the number of positive terms taken -/
  pos : ℕ
  /-- the number of negative terms taken -/
  neg : ℕ

/-- The term that the rule takes next: the next of `1, 1/3, 1/5, …` if the sum so far is at most
`1.2`, and the next of `-1/2, -1/4, -1/6, …` if it is larger. -/
def next (t : State) : ℚ :=
  if t.sum ≤ 1.2 then 1 / (2 * t.pos + 1) else -(1 / (2 * t.neg + 2))

/-- The state after `n` terms. -/
def after : ℕ → State
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => ⟨(after n).sum + next (after n),
      if (after n).sum ≤ 1.2 then (after n).pos + 1 else (after n).pos,
      if (after n).sum ≤ 1.2 then (after n).neg else (after n).neg + 1⟩

/-- The term with the number `n`, for `n = 1, 2, 3, …`. -/
def term (n : ℕ) : ℚ := next (after (n - 1))

/-- `steering`: the third, the fourth and the seventh term have the denominators 2, 5 and 4. All
terms and sums that the explanation names follow. -/
theorem steering :
    ((term 3).den = 2 ∧ (term 4).den = 5 ∧ (term 7).den = 4) ∧
    (term 1 = 1 ∧ term 2 = 1 / 3 ∧ term 3 = -(1 / 2) ∧ term 4 = 1 / 5 ∧ term 5 = 1 / 7 ∧
      term 6 = 1 / 9 ∧ term 7 = -(1 / 4)) ∧
    ((after 1).sum = 1 ∧
      (1.33 ≤ (after 2).sum ∧ (after 2).sum < 1.34) ∧
      (0.83 ≤ (after 3).sum ∧ (after 3).sum < 0.84) ∧
      (1.03 ≤ (after 4).sum ∧ (after 4).sum < 1.04) ∧
      (1.17 ≤ (after 5).sum ∧ (after 5).sum < 1.18) ∧
      (1.28 ≤ (after 6).sum ∧ (after 6).sum < 1.29)) := by
  have a1 : after 1 = ⟨1, 1, 0⟩ := by norm_num [after, next]
  have a2 : after 2 = ⟨4 / 3, 2, 0⟩ := by rw [after, a1]; norm_num [next]
  have a3 : after 3 = ⟨5 / 6, 2, 1⟩ := by rw [after, a2]; norm_num [next]
  have a4 : after 4 = ⟨31 / 30, 3, 1⟩ := by rw [after, a3]; norm_num [next]
  have a5 : after 5 = ⟨247 / 210, 4, 1⟩ := by rw [after, a4]; norm_num [next]
  have a6 : after 6 = ⟨811 / 630, 5, 1⟩ := by rw [after, a5]; norm_num [next]
  have t1 : term 1 = 1 := by norm_num [term, after, next]
  have t2 : term 2 = 1 / 3 := by rw [term, a1]; norm_num [next]
  have t3 : term 3 = -(1 / 2) := by rw [term, a2]; norm_num [next]
  have t4 : term 4 = 1 / 5 := by rw [term, a3]; norm_num [next]
  have t5 : term 5 = 1 / 7 := by rw [term, a4]; norm_num [next]
  have t6 : term 6 = 1 / 9 := by rw [term, a5]; norm_num [next]
  have t7 : term 7 = -(1 / 4) := by rw [term, a6]; norm_num [next]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨t1, t2, t3, t4, t5, t6, t7⟩, ?_⟩
  · rw [t3]; norm_num
  · rw [t4]; norm_num
  · rw [t7]; norm_num
  · rw [a1, a2, a3, a4, a5, a6]; norm_num

/-- `value-of-the-product`: the two sums have the values 9 and 4. Behind it: for `|q| < 1` the
square of `1 + q + q² + ⋯` is `1 + 2q + 3q² + ⋯`, because there are `n + 1` pairs `(i, j)` with
`i + j = n`, and for each of them the product `q^i q^j` is `q^n`. -/
theorem value_of_the_product :
    ValueIs (fun n => n * (2 / 3) ^ (n - 1)) 9 ∧
    ValueIs (fun n => n / 2 ^ (n - 1)) 4 ∧
    -- the products `q^i q^j` with `i + j = n`: there are `n + 1`, and each is `q^n`
    (∀ (q : ℝ) (n : ℕ), (∀ p ∈ antidiagonal n, q ^ p.1 * q ^ p.2 = q ^ n) ∧
      (antidiagonal n).card = n + 1 ∧
      ∑ p ∈ antidiagonal n, q ^ p.1 * q ^ p.2 = (n + 1) * q ^ n) ∧
    -- the value for every `q` with `|q| < 1`
    (∀ q : ℝ, |q| < 1 → ValueIs (fun n => q ^ (n - 1)) (1 / (1 - q)) ∧
      ValueIs (fun n => n * q ^ (n - 1)) (1 / (1 - q) ^ 2)) ∧
    -- the two numbers
    (1 / (1 - 2 / 3 : ℝ) ^ 2 = 3 ^ 2 ∧ (3 : ℝ) ^ 2 = 9 ∧
      1 / (1 - 1 / 2 : ℝ) ^ 2 = 2 ^ 2 ∧ (2 : ℝ) ^ 2 = 4) := by
  have diag (q : ℝ) (n : ℕ) : ∀ p ∈ antidiagonal n, q ^ p.1 * q ^ p.2 = q ^ n := fun p hp => by
    rw [← pow_add, mem_antidiagonal.1 hp]
  have total (q : ℝ) (n : ℕ) :
      ∑ p ∈ antidiagonal n, q ^ p.1 * q ^ p.2 = (n + 1) * q ^ n := by
    rw [sum_congr rfl (diag q n), sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast
    ring
  have main (q : ℝ) (hq : |q| < 1) : ValueIs (fun n => q ^ (n - 1)) (1 / (1 - q)) ∧
      ValueIs (fun n => n * q ^ (n - 1)) (1 / (1 - q) ^ 2) := by
    have g := hasSum_geometric_of_abs_lt_one hq
    have hs : Summable fun n => ‖q ^ n‖ := by
      simpa only [norm_pow, Real.norm_eq_abs] using summable_geometric_of_lt_one (abs_nonneg q) hq
    have p := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs
    have ps := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs).of_norm
    have h := ps.hasSum
    rw [← p, g.tsum_eq] at h
    refine ⟨?_, ?_⟩
    · rw [one_div]
      exact g.tendsto_sum_nat.congr fun n => by rw [S_eq]; rfl
    · rw [show 1 / (1 - q) ^ 2 = (1 - q)⁻¹ * (1 - q)⁻¹ by rw [one_div, sq, mul_inv]]
      refine h.tendsto_sum_nat.congr fun n => ?_
      rw [S_eq]
      exact sum_congr rfl fun i _ => by rw [total]; push_cast; rfl
  refine ⟨?_, ?_, fun q n => ⟨diag q n, Nat.card_antidiagonal n, total q n⟩, main, by norm_num⟩
  · have := (main (2 / 3) (by norm_num [abs_lt])).2
    norm_num at this
    exact this
  · have := (main (1 / 2) (by norm_num [abs_lt])).2
    rw [show 1 / (1 - 1 / 2 : ℝ) ^ 2 = 4 by norm_num] at this
    simpa only [one_div, inv_pow, ← div_eq_mul_inv] using this

/-- `term-by-term`: no. For `a_n = b_n = (-1)^n/√n` both sums have a value, but `a_n b_n = 1/n`, and
the sum of these passes every bound. If both sums have a value and one of them converges
absolutely, the answer is yes. -/
theorem term_by_term :
    ¬ (∀ a b : ℕ → ℝ, HasValue a → HasValue b → HasValue fun n => a n * b n) ∧
    (HasValue (fun n => (-1) ^ n / √(n : ℝ)) ∧
      (∀ n : ℕ, (-1) ^ n / √(n : ℝ) * ((-1) ^ n / √(n : ℝ)) = 1 / (n : ℝ)) ∧
      PassesEveryBound fun n => 1 / (n : ℝ)) ∧
    (∀ a b : ℕ → ℝ, HasValue a → HasValue b →
      (HasValue (fun n => |a n|) ∨ HasValue fun n => |b n|) → HasValue fun n => a n * b n) := by
  have v : HasValue fun n => (-1) ^ n / √(n : ℝ) := by
    simpa only [mul_one_div] using sqrt_hasValue
  have e (n : ℕ) : (-1) ^ n / √(n : ℝ) * ((-1) ^ n / √(n : ℝ)) = 1 / (n : ℝ) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n), ← mul_pow]
    norm_num
  have key (a b : ℕ → ℝ) (hb : HasValue b) (ha : HasValue fun n => |a n|) :
      HasValue fun n => a n * b n := by
    obtain ⟨C, hC⟩ := (terms_zero hb).abs.bddAbove_range
    rw [hasValue_iff fun _ _ => abs_nonneg _] at ha
    have : Summable fun i => a (i + 1) * b (i + 1) := by
      refine Summable.of_norm_bounded (ha.mul_right C) fun i => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC ⟨i + 1, rfl⟩) (abs_nonneg _)
    exact ⟨_, this.hasSum.tendsto_sum_nat.congr fun n => (S_eq _ n).symm⟩
  refine ⟨fun h => ?_, ⟨v, e, harmonic_passes⟩, ?_⟩
  · have := h _ _ v v
    simp only [e] at this
    exact (passes_iff fun n _ => by positivity).1 harmonic_passes this
  · rintro a b ha hb (h | h)
    · exact key a b hb h
    · simpa only [mul_comm] using key b a ha h

end Arche.Drills.Items.TheHeadStart

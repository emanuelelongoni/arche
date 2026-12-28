import Arche.Lessons.MeasureTheory.Recurrence
import Mathlib.Analysis.Real.OfDigits

/-! The first digits again (`x.ana.recurrence.digits-again`).
The space is `[0,1)` with length: the measure `volume.restrict (Ico 0 1)` on `ℝ`. The digits are
Mathlib's `Real.digits x 10`, numbered from `0`: the digit `i` is the last digit of `⌊x·10^(i+1)⌋`.
This is the expansion in which not all digits from some place on are `9`. -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Arche.Lessons.Next.N14Return.DigitsAgain

/-- Length on `[0,1)`. -/
noncomputable abbrev len : Measure ℝ := volume.restrict (Ico 0 1)

/-- The map `T`: the fractional part of `10x`. -/
noncomputable def T (x : ℝ) : ℝ := Int.fract (10 * x)

theorem T_mem (x : ℝ) : T x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem T_measurable : Measurable T := measurable_fract.comp (measurable_const_mul 10)

/-! ### Part (a) -/

/-- Step 1. The preimage of `[a,b)` consists of ten intervals of a tenth of its length. -/
theorem preimage_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    T ⁻¹' Ico a b ∩ Ico 0 1 = ⋃ j ∈ Finset.range 10, Ico ((a + (j : ℕ)) / 10) ((b + (j : ℕ)) / 10) := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_iUnion, Finset.mem_range, exists_prop, T]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hf := Nat.floor_le (show 0 ≤ 10 * x by linarith)
    have e : Int.fract (10 * x) = 10 * x - (⌊10 * x⌋₊ : ℝ) := by
      rw [Int.fract, ← natCast_floor_eq_intCast_floor (show 0 ≤ 10 * x by linarith)]
    rw [e] at h1 h2
    refine ⟨⌊10 * x⌋₊, ?_, by linarith, by linarith⟩
    exact (Nat.floor_lt (by linarith)).2 (by push_cast; linarith)
  · rintro ⟨j, hj, h1, h2⟩
    have hj' : (j : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have e : Int.fract (10 * x) = 10 * x - j := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, j, by push_cast; ring⟩
    rw [e]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Step 1. The total length of the ten intervals is `b - a`. -/
theorem len_preimage_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    len (T ⁻¹' Ico a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply (T_measurable measurableSet_Ico), preimage_Ico ha hb,
    measure_biUnion_finset _ fun _ _ => measurableSet_Ico]
  · simp only [Real.volume_Ico]
    rw [Finset.sum_congr rfl fun j _ => by
      rw [show (b + (j : ℕ)) / 10 - (a + (j : ℕ)) / 10 = (b - a) / 10 by ring]]
    rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul]
    congr 1
    simp; ring
  · intro i _ j _ hij
    refine disjoint_left.2 fun x hx hy => hij ?_
    have key : ∀ m n : ℕ, x ∈ Ico ((a + (m : ℕ)) / 10) ((b + (m : ℕ)) / 10) →
        x ∈ Ico ((a + (n : ℕ)) / 10) ((b + (n : ℕ)) / 10) → m ≤ n := by
      intro m n h1 h2
      have : (m : ℝ) < n + 1 := by linarith [h1.1, h2.2]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    exact le_antisymm (key i j hx hy) (key j i hy hx)

/-- Part (a). The two measures agree on the intervals `[a,b)`, so they agree on all Borel sets. -/
theorem part_a : MeasurePreserving T len len := by
  refine ⟨T_measurable, Measure.ext_of_Ico _ _ fun a b _ => ?_⟩
  have e0 : len (Ico a b) = ENNReal.ofReal (b ⊓ 1 - a ⊔ 0) := by
    rw [Measure.restrict_apply measurableSet_Ico, Ico_inter_Ico, Real.volume_Ico]
  rw [Measure.map_apply T_measurable measurableSet_Ico, e0]
  have e : T ⁻¹' Ico a b = T ⁻¹' Ico (a ⊔ 0) (b ⊓ 1) := by
    ext x
    have := T_mem x
    simp only [mem_preimage, mem_Ico, sup_le_iff, lt_inf_iff] at this ⊢
    tauto
  rw [e]
  rcases lt_or_ge (a ⊔ 0) (b ⊓ 1) with _ | hge
  · exact len_preimage_Ico le_sup_right inf_le_right
  · rw [Ico_eq_empty (not_lt.2 hge), preimage_empty, measure_empty,
      ENNReal.ofReal_of_nonpos (by linarith)]

/-! ### Part (b) -/

/-- The digits of `T(x)` are those of `x` without the first. -/
theorem digits_T {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (i : ℕ) :
    Real.digits (T x) 10 i = Real.digits x 10 (i + 1) := by
  have h0 : 0 ≤ 10 * x := by linarith [hx.1]
  have e : x * ((10 : ℕ) : ℝ) ^ (i + 1 + 1) =
      T x * ((10 : ℕ) : ℝ) ^ (i + 1) + ((⌊10 * x⌋₊ * 10 ^ (i + 1) : ℕ) : ℝ) := by
    rw [T, Int.fract, ← natCast_floor_eq_intCast_floor h0]
    push_cast
    ring
  have hT : 0 ≤ T x * ((10 : ℕ) : ℝ) ^ (i + 1) := mul_nonneg (T_mem x).1 (by positivity)
  apply Fin.ext
  simp only [Real.digits, Fin.val_ofNat]
  rw [e, Nat.floor_add_natCast hT, pow_succ 10 i, ← mul_assoc, Nat.add_mul_mod_self_right]

theorem iterate_mem {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : ∀ n : ℕ, T^[n] x ∈ Ico (0 : ℝ) 1
  | 0 => hx
  | n + 1 => by rw [Function.iterate_succ_apply']; exact T_mem _

/-- Step 2. The digits of `Tⁿ(x)` are those of `x` without the first `n`. -/
theorem digits_iterate {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n i : ℕ) :
    Real.digits (T^[n] x) 10 i = Real.digits x 10 (n + i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', digits_T (iterate_mem hx n), ih]
    congr 1
    omega

/-- The interval of the numbers `x` with `⌊10ᵏx⌋ = m`. -/
noncomputable def block (k m : ℕ) : Set ℝ := Ico ((m : ℝ) / 10 ^ k) (((m : ℝ) + 1) / 10 ^ k)

theorem mem_block {x : ℝ} (hx : 0 ≤ x) (k m : ℕ) : x ∈ block k m ↔ ⌊x * 10 ^ k⌋₊ = m := by
  have h : (0 : ℝ) < 10 ^ k := by positivity
  rw [Nat.floor_eq_iff (by positivity), block, mem_Ico, div_le_iff₀ h, lt_div_iff₀ h]

theorem volume_block (k m : ℕ) : volume (block k m) = ENNReal.ofReal ((10 ^ k)⁻¹) := by
  rw [block, Real.volume_Ico]
  congr 1
  ring

/-- Step 2. The numbers of `[0,1)` that begin with the same `k` digits as `x` form an interval of
the length `10⁻ᵏ`. -/
theorem same_block {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    (∀ i < k, Real.digits y 10 i = Real.digits x 10 i) ↔ y ∈ block k ⌊x * 10 ^ k⌋₊ := by
  rw [mem_block hy.1]
  induction k with
  | zero =>
    have h1 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hx.2
    have h2 : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.2 hy.2
    simp [h1, h2]
  | succ k ih =>
    have hd : ∀ z : ℝ, ⌊z * 10 ^ (k + 1)⌋₊ / 10 = ⌊z * 10 ^ k⌋₊ := fun z => by
      have := Nat.floor_div_natCast (z * 10 ^ (k + 1)) 10
      rw [← this]
      congr 1
      push_cast
      rw [pow_succ]
      field_simp
    have hl : Real.digits y 10 k = Real.digits x 10 k ↔
        ⌊y * 10 ^ (k + 1)⌋₊ % 10 = ⌊x * 10 ^ (k + 1)⌋₊ % 10 := by
      simp only [Real.digits, Fin.ext_iff, Fin.val_ofNat, Nat.cast_ofNat]
    have hs : (∀ i < k + 1, Real.digits y 10 i = Real.digits x 10 i) ↔
        (∀ i < k, Real.digits y 10 i = Real.digits x 10 i) ∧
          Real.digits y 10 k = Real.digits x 10 k := by
      constructor
      · exact fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact h1 i h
        · exact h2
    rw [hs, ih, hl, ← hd x, ← hd y]
    omega

/-- Part (b). For almost every `x` the first `k` digits stand at infinitely many places `n`. -/
theorem part_b : ∀ᵐ x ∂len, ∀ k ≥ 1, ∀ N : ℕ, ∃ n > N, ∀ i < k,
    Real.digits x 10 (n + i) = Real.digits x 10 i := by
  have hP : ∀ᵐ x ∂len, ∀ k m : ℕ, x ∈ block k m → ∀ N : ℕ, ∃ n > N, T^[n] x ∈ block k m :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun m =>
      Arche.Lessons.MeasureTheory.Recurrence.returns part_a measurableSet_Ico
  filter_upwards [hP, ae_restrict_mem measurableSet_Ico] with x hx hI k _ N
  obtain ⟨n, hn, hT⟩ := hx k ⌊x * 10 ^ k⌋₊ ((mem_block hI.1 k _).2 rfl) N
  refine ⟨n, hn, fun i hi => ?_⟩
  rw [← digits_iterate hI n i]
  exact (same_block hI (iterate_mem hI n) k).2 hT i hi

/-! ### Part (c) -/

open scoped Classical in
/-- The digits `1 2 0 2 0 0 2 0 0 0 2 …`: after the first digit a `2` stands at the places
`1, 3, 6, 10, …`, and `0` at all others. -/
noncomputable def e (n : ℕ) : Fin 10 :=
  if n = 0 then 1 else if ∃ j ≥ 1, 2 * n = j * (j + 1) then 2 else 0

/-- The number with these digits. -/
noncomputable def number : ℝ := Real.ofDigits e

theorem e_le (n : ℕ) : (e n : ℕ) ≤ 2 := by
  unfold e
  split_ifs <;> decide

/-- The first digit and the rest of a number that is given by digits. -/
theorem ten_mul_ofDigits (d : ℕ → Fin 10) :
    10 * Real.ofDigits d = (d 0 : ℕ) + Real.ofDigits fun i => d (i + 1) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits d 1]
  simp [Real.ofDigitsTerm]
  ring

theorem ofDigits_lt {d : ℕ → Fin 10} (hd : ∀ n, (d n : ℕ) ≤ 2) : Real.ofDigits d < 1 := by
  have h1 := ten_mul_ofDigits d
  have h2 := Real.ofDigits_le_one fun i => d (i + 1)
  have h3 : ((d 0 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hd 0
  linarith

theorem T_ofDigits {d : ℕ → Fin 10} (hd : ∀ n, (d n : ℕ) ≤ 2) :
    T (Real.ofDigits d) = Real.ofDigits fun i => d (i + 1) := by
  rw [T, ten_mul_ofDigits, Int.fract_natCast_add, Int.fract_eq_self]
  exact ⟨Real.ofDigits_nonneg _, ofDigits_lt fun n => hd (n + 1)⟩

theorem first_digit {d : ℕ → Fin 10} (hd : ∀ n, (d n : ℕ) ≤ 2) :
    Real.digits (Real.ofDigits d) 10 0 = d 0 := by
  apply Fin.ext
  have h : Real.ofDigits d * ((10 : ℕ) : ℝ) ^ (0 + 1) =
      Real.ofDigits (fun i => d (i + 1)) + ((d 0 : ℕ) : ℝ) := by
    have := ten_mul_ofDigits d
    push_cast
    linarith
  simp only [Real.digits, Fin.val_ofNat]
  rw [h, Nat.floor_add_natCast (Real.ofDigits_nonneg _),
    Nat.floor_eq_zero.2 (ofDigits_lt fun n => hd (n + 1)), zero_add, Nat.mod_eq_of_lt (d 0).2]

theorem iterate_ofDigits {d : ℕ → Fin 10} (hd : ∀ n, (d n : ℕ) ≤ 2) (n : ℕ) :
    T^[n] (Real.ofDigits d) = Real.ofDigits fun i => d (i + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, T_ofDigits fun i => hd _]
    congr 1
    ext i
    rw [show i + 1 + n = i + (n + 1) by omega]

theorem number_mem : number ∈ Ico (0 : ℝ) 1 := ⟨Real.ofDigits_nonneg _, ofDigits_lt e_le⟩

/-- The digits of the number are the given ones. -/
theorem digits_number (n : ℕ) : Real.digits number 10 n = e n := by
  have h1 := digits_iterate number_mem n 0
  rw [number, iterate_ofDigits e_le, first_digit fun i => e_le _, zero_add, add_zero] at h1
  exact h1.symm

/-- Step 3. The digits are not periodic from any place on. -/
theorem not_periodic {n p : ℕ} (hp : 1 ≤ p) : ¬ ∀ j ≥ n, e (j + p) = e j := by
  intro h
  let j := n + p + 1
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self j
  have hjt : j ≤ t := by nlinarith [show 1 ≤ j by omega]
  have h2 : e t = 2 := by
    rw [e, ite_eq_right (by omega), ite_eq_left ⟨j, by omega, by omega⟩]
  have h3 := h t (by omega)
  rw [h2, e, ite_eq_right (by omega)] at h3
  split_ifs at h3 with h4
  · obtain ⟨i, _, hi⟩ := h4
    have h5 : j < i := by
      by_contra hc
      have : i * (i + 1) ≤ j * (j + 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h6 : (j + 1) * (j + 1 + 1) ≤ i * (i + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h7 : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * j + 2 := by ring
    omega
  · exact absurd h3 (by decide)

/-- Step 3. A rational number has digits that are periodic from some place on. -/
theorem rational_periodic {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hq : ¬ Irrational x) :
    ∃ n p : ℕ, 1 ≤ p ∧ ∀ j ≥ n, Real.digits x 10 (j + p) = Real.digits x 10 j := by
  obtain ⟨q, rfl⟩ := not_not.1 hq
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hz : ∀ n : ℕ, ∃ z : ℤ, T^[n] (q : ℝ) * q.den = z := by
    intro n
    induction n with
    | zero => exact ⟨q.num, by
      rw [Function.iterate_zero_apply]; exact_mod_cast Rat.mul_den_eq_num q⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨10 * z - ⌊10 * T^[n] (q : ℝ)⌋ * q.den, ?_⟩
      rw [Function.iterate_succ_apply', T, Int.fract, sub_mul, mul_assoc, hz]
      push_cast
      rfl
  choose z hz using hz
  have hmem : ∀ n, z n ∈ Ico (0 : ℤ) q.den := fun n => by
    have h := iterate_mem hx n
    constructor
    · have : (0 : ℝ) ≤ z n := hz n ▸ mul_nonneg h.1 hd.le
      exact_mod_cast this
    · have : (z n : ℝ) < q.den := by rw [← hz n]; nlinarith [h.2]
      exact_mod_cast this
  obtain ⟨m, n, hne, hmn⟩ := Finite.exists_ne_map_eq_of_infinite
    fun n => (⟨z n, hmem n⟩ : Ico (0 : ℤ) q.den)
  have key : ∀ m n : ℕ, m < n → z m = z n →
      ∃ n p : ℕ, 1 ≤ p ∧ ∀ j ≥ n, Real.digits (q : ℝ) 10 (j + p) = Real.digits (q : ℝ) 10 j := by
    intro m n hlt h
    have hT : T^[m] (q : ℝ) = T^[n] (q : ℝ) :=
      mul_right_cancel₀ hd.ne' (by rw [hz, hz, h])
    refine ⟨m, n - m, by omega, fun j hj => ?_⟩
    have h1 := digits_iterate hx m (j - m)
    have h2 := digits_iterate hx n (j - m)
    rw [show m + (j - m) = j by omega] at h1
    rw [show n + (j - m) = j + (n - m) by omega] at h2
    rw [← h1, ← h2, hT]
  have hz' : z m = z n := congrArg Subtype.val hmn
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key m n hlt hz'
  · exact key n m hlt hz'.symm

/-- Part (c). The number `0.12020020002…` is irrational, and its first digit never comes again. -/
theorem part_c : number ∈ Ico (0 : ℝ) 1 ∧ Irrational number ∧ (∀ n, Real.digits number 10 n = e n) ∧
    ∀ n ≥ 1, Real.digits number 10 n ≠ Real.digits number 10 0 := by
  refine ⟨number_mem, ?_, digits_number, fun n hn => ?_⟩
  · by_contra hq
    obtain ⟨n, p, hp, h⟩ := rational_periodic number_mem hq
    simp only [digits_number] at h
    exact not_periodic hp h
  · rw [digits_number, digits_number]
    unfold e
    rw [ite_eq_right (by omega), ite_eq_left rfl]
    split_ifs <;> decide

/-- `x.ana.recurrence.digits-again.solution` -/
theorem digits_again :
    MeasurePreserving T len len ∧
    (∀ᵐ x ∂len, ∀ k ≥ 1, ∀ N : ℕ, ∃ n > N, ∀ i < k,
      Real.digits x 10 (n + i) = Real.digits x 10 i) ∧
    (number ∈ Ico (0 : ℝ) 1 ∧ Irrational number ∧ (∀ n, Real.digits number 10 n = e n) ∧
      ∀ n ≥ 1, Real.digits number 10 n ≠ Real.digits number 10 0) :=
  ⟨part_a, part_b, part_c⟩

end Arche.Lessons.Next.N14Return.DigitsAgain

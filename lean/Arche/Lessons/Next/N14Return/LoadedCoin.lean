import Arche.Lessons.Next.N14Return.Throws

/-! A loaded die, ten tosses, and two words (`ana.recurrence.eg-loaded-coin`). -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Arche.Lessons.Next.N14Return.LoadedCoin

open Words Throws

/-! ### The die -/

/-- The die: almost every sequence contains every number, and the mean number of further throws
until the first number comes again is `6`. -/
theorem die {P : Measure (Fin 6)} [IsProbabilityMeasure P] (hP : ∀ a, 0 < P {a}) :
    (∀ᵐ x ∂(law P), ∀ a, ∃ n, x n = a) ∧
    ∫⁻ x, (retTime shift {y | y 0 = x 0} x : ℝ≥0∞) ∂(law P) = 6 := by
  constructor
  · refine ae_all_iff.2 fun a => (every_word hP one_pos fun _ => a).mono fun x ⟨n, hn⟩ => ⟨n, ?_⟩
    simpa [shift_iterate] using hn 0
  · simpa using mean_word hP one_pos

/-! ### Ten tosses. The side `H` is `true`, and `T` is `false`. -/

/-- For every coin with two possible sides the mean number of further tosses until the last ten
spell the word of the first ten is `1024`. -/
theorem ten_tosses {P : Measure Bool} [IsProbabilityMeasure P] (hP : ∀ a, 0 < P {a}) :
    ∫⁻ x, (retTime shift {y | ∀ i < 10, y i = x i} x : ℝ≥0∞) ∂(law P) = 1024 := by
  rw [mean_word hP (by norm_num)]
  norm_num

/-- For a fair coin that has shown ten heads the chance is `1/2` that one more toss is enough. -/
theorem ten_heads {P : Measure Bool} [IsProbabilityMeasure P] (hP : ∀ a, P {a} = 2⁻¹) :
    (law P (piece fun _ : Fin 10 => true))⁻¹ *
      law P (piece (fun _ : Fin 10 => true) ∩
        {x | retTime shift (piece fun _ : Fin 10 => true) x = 1}) = 2⁻¹ := by
  have hset : piece (fun _ : Fin 10 => true) ∩
      {x | retTime shift (piece fun _ : Fin 10 => true) x = 1} = piece fun _ : Fin 11 => true := by
    ext x
    have h1 : retTime shift (piece fun _ : Fin 10 => true) x = 1 ↔
        ∀ i : Fin 10, x (i + 1) = true := by
      have := retTime_eq_coe (T := shift) (A := piece fun _ : Fin 10 => true) (x := x) (n := 1)
      rw [Nat.cast_one] at this
      rw [this]
      exact ⟨fun h => h.2.1, fun h => ⟨le_rfl, h, fun i _ _ => by omega⟩⟩
    simp only [mem_inter_iff, mem_ofPred_eq, h1]
    constructor
    · rintro ⟨h2, h3⟩ i
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · have := h2 0
        rw [h]; exact this
      · have := h3 ⟨i - 1, by omega⟩
        simpa [Nat.sub_add_cancel h] using this
    · intro h
      exact ⟨fun i => h ⟨i, by omega⟩, fun i => h ⟨i + 1, by omega⟩⟩
  rw [hset, law_piece, law_piece]
  simp only [hP, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_succ _ 10, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by finiteness), one_mul]

/-! ### Two words -/

/-- The number of tosses until the word of `A`, of the length two, appears for the first time:
two more than the first time `n ≥ 0` at which it stands at the places `n, n+1`. -/
noncomputable def tosses (A : Set (ℕ → Bool)) (x : ℕ → Bool) : ℕ∞ := arrTime shift A x + 2

/-- If `x` is not in `A` at the times `1, …, k-1`, its return is the wait from the time `k` on. -/
theorem retTime_eq_add {X : Type*} {T : X → X} {A : Set X} {x : X} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ i, 1 ≤ i → i < k → T^[i] x ∉ A) : retTime T A x = k + arrTime T A (T^[k] x) := by
  rcases eq_or_ne (arrTime T A (T^[k] x)) ⊤ with ht | ht
  · rw [ht, add_top, retTime_eq_top]
    intro i hi
    rcases lt_or_ge i k with hik | hik
    · exact h i hi hik
    · intro hA
      refine arrTime_eq_top.1 ht (mem_visitors.2 ⟨i - k, ?_⟩)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hik]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
    obtain ⟨h1, h2⟩ := arrTime_eq_coe.1 hn.symm
    rw [← hn, ← Nat.cast_add, retTime_eq_coe]
    refine ⟨by omega, by rwa [add_comm, Function.iterate_add_apply], fun i hi hin => ?_⟩
    rcases lt_or_ge i k with hik | hik
    · exact h i hi hik
    · have := h2 (i - k) (by omega)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hik] at this

/-- The words `HH` and `HT`. -/
abbrev HH : Set (ℕ → Bool) := piece ![true, true]
abbrev HT : Set (ℕ → Bool) := piece ![true, false]

theorem measurable_tosses {m : ℕ} (w : Fin m → Bool) :
    Measurable fun x => (tosses (piece w) x : ℝ≥0∞) := by
  simp only [tosses, ENat.toENNReal_add]
  exact (measurable_arrTime shift_measurable (measurableSet_piece w)).add measurable_const

section Fair

variable {P : Measure Bool} [IsProbabilityMeasure P]

/-- For a fair coin every word of the length `m` has the measure `2⁻ᵐ`. -/
theorem fair_piece (hP : ∀ a, P {a} = 2⁻¹) {m : ℕ} (w : Fin m → Bool) :
    law P (piece w) = (2 ^ m)⁻¹ := by
  rw [law_piece]
  simp [hP, ENNReal.inv_pow]

/-- Every word of positive length has the integral `1` of the return time over its piece. -/
theorem return_integral (hP : ∀ a, P {a} = 2⁻¹) {m : ℕ} (hm : 0 < m) (w : Fin m → Bool) :
    ∫⁻ x in piece w, (retTime shift (piece w) x : ℝ≥0∞) ∂(law P) = 1 := by
  rw [(MeanWait.mean_wait (shift_preserves P) (measurableSet_piece w)).1]
  have h := every_word (P := P) (fun a => by rw [hP]; simp) hm w
  have := measure_congr (eventuallyEqSet_univ.2 (h.mono fun x hx => mem_visitors.2 hx))
  rwa [measure_univ] at this

/-- After `HT` the return takes as long as the first arrival. -/
theorem after_HT {x : ℕ → Bool} (hx : x ∈ HT) :
    retTime shift HT x = tosses HT (shift^[2] x) := by
  rw [retTime_eq_add (k := 2) (by norm_num), tosses, add_comm]
  · rfl
  · intro i h1 h2 h
    obtain rfl : i = 1 := by omega
    have e1 : x 1 = false := hx 1
    have e2 : x 1 = true := h 0
    simp [e1] at e2

/-- After `HHH` one toss is enough. -/
theorem after_HHH {x : ℕ → Bool} (hx : x ∈ piece ![true, true, true]) :
    retTime shift HH x = 1 := by
  have e1 : x 1 = true := hx 1
  have e2 : x 2 = true := hx 2
  refine retTime_eq_coe.2 ⟨le_rfl, ?_, fun i _ _ => by omega⟩
  intro i
  fin_cases i
  · exact e1
  · exact e2

/-- After `HHT` one toss is used, and one begins anew. -/
theorem after_HHT {x : ℕ → Bool} (hx : x ∈ piece ![true, true, false]) :
    retTime shift HH x = 1 + tosses HH (shift^[3] x) := by
  have e2 : x 2 = false := hx 2
  rw [retTime_eq_add (k := 3) (by norm_num), tosses]
  · push_cast
    rw [add_comm (arrTime _ _ _) 2, ← add_assoc]
    norm_num
  · intro i h1 h2 h
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    · have e : x 2 = true := h 1
      simp [e2] at e
    · have e : x 2 = true := h 0
      simp [e2] at e

/-- `v = 4`. -/
theorem wait_HT (hP : ∀ a, P {a} = 2⁻¹) : ∫⁻ x, (tosses HT x : ℝ≥0∞) ∂(law P) = 4 := by
  have h1 := return_integral hP (by norm_num) ![true, false]
  rw [setLIntegral_congr_fun (measurableSet_piece _)
    (g := fun x => (tosses HT (shift^[2] x) : ℝ≥0∞)) fun x hx => by simp only [after_HT hx]] at h1
  rw [piece_eq_box, lintegral_anew P _ (measurable_tosses _), ← piece_eq_box, fair_piece hP] at h1
  calc ∫⁻ x, (tosses HT x : ℝ≥0∞) ∂(law P)
      = 2 ^ 2 * ((2 ^ 2)⁻¹ * ∫⁻ x, (tosses HT x : ℝ≥0∞) ∂(law P)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ = 2 ^ 2 * 1 := congrArg _ h1
    _ = 4 := by norm_num

/-- `u = 6`. The equation of the text, `4 = 1/2 + (1 + u)/2`, is here multiplied by the measure
`1/4` of the piece: `1 = 1/8 + (1 + u)/8`. -/
theorem wait_HH (hP : ∀ a, P {a} = 2⁻¹) : ∫⁻ x, (tosses HH x : ℝ≥0∞) ∂(law P) = 6 := by
  set u := ∫⁻ x, (tosses HH x : ℝ≥0∞) ∂(law P) with hu
  have h1 := return_integral hP (by norm_num) ![true, true]
  have hU : HH = piece ![true, true, true] ∪ piece ![true, true, false] := by
    ext x
    simp only [mem_union, piece, mem_ofPred_eq, Fin.forall_fin_succ]
    cases h : x 2 <;> simp [h]
  have hd : Disjoint (piece ![true, true, true]) (piece ![true, true, false]) :=
    disjoint_left.2 fun x h h' => by
      have e1 : x 2 = true := h 2
      have e2 : x 2 = false := h' 2
      simp [e1] at e2
  have hA : ∫⁻ x in piece ![true, true, true], (retTime shift HH x : ℝ≥0∞) ∂(law P) = 8⁻¹ := by
    rw [setLIntegral_congr_fun (measurableSet_piece _) (g := fun _ => (1 : ℝ≥0∞))
      fun x hx => by simp only [after_HHH hx]; simp, setLIntegral_one, fair_piece hP]
    norm_num
  have hB : ∫⁻ x in piece ![true, true, false], (retTime shift HH x : ℝ≥0∞) ∂(law P) =
      8⁻¹ * (1 + u) := by
    have hm : Measurable fun x => (1 : ℝ≥0∞) + (tosses HH x : ℝ≥0∞) :=
      measurable_const.add (measurable_tosses _)
    rw [setLIntegral_congr_fun (measurableSet_piece _)
      (g := fun x => (1 : ℝ≥0∞) + (tosses HH (shift^[3] x) : ℝ≥0∞))
      fun x hx => by simp only [after_HHT hx]; simp]
    rw [piece_eq_box, lintegral_anew P _ hm, ← piece_eq_box, fair_piece hP,
      lintegral_add_left measurable_const, ← hu]
    norm_num
  have h2 : ∫⁻ x in HH, (retTime shift HH x : ℝ≥0∞) ∂(law P) = 8⁻¹ + 8⁻¹ * (1 + u) := by
    nth_rewrite 1 [hU]
    rw [lintegral_union (measurableSet_piece _) hd, hA, hB]
  rw [h2] at h1
  have h3 : 2 + u = 2 + 6 := by
    calc 2 + u = 8 * (8⁻¹ + 8⁻¹ * (1 + u)) := by
          rw [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul,
            ← add_assoc, one_add_one_eq_two]
      _ = 2 + 6 := by rw [h1]; norm_num
  exact (ENNReal.add_right_inj (by simp)).1 h3

end Fair

/-- `ana.recurrence.eg-loaded-coin` -/
theorem loaded_coin :
    -- the shift preserves the law of the sequence
    (∀ (P : Measure (Fin 6)) [IsProbabilityMeasure P], MeasurePreserving shift (law P) (law P)) ∧
    (∀ (P : Measure Bool) [IsProbabilityMeasure P], MeasurePreserving shift (law P) (law P)) ∧
    -- the die
    (∀ (P : Measure (Fin 6)) [IsProbabilityMeasure P], (∀ a, 0 < P {a}) →
      (∀ᵐ x ∂(law P), ∀ a, ∃ n, x n = a) ∧
      ∫⁻ x, (retTime shift {y | y 0 = x 0} x : ℝ≥0∞) ∂(law P) = 6) ∧
    -- ten tosses
    (∀ (P : Measure Bool) [IsProbabilityMeasure P], (∀ a, 0 < P {a}) →
      ∫⁻ x, (retTime shift {y | ∀ i < 10, y i = x i} x : ℝ≥0∞) ∂(law P) = 1024) ∧
    -- the fair coin
    (∀ (P : Measure Bool) [IsProbabilityMeasure P], (∀ a, P {a} = 2⁻¹) →
      (law P (piece fun _ : Fin 10 => true))⁻¹ *
        law P (piece (fun _ : Fin 10 => true) ∩
          {x | retTime shift (piece fun _ : Fin 10 => true) x = 1}) = 2⁻¹ ∧
      law P HH = 4⁻¹ ∧ law P HT = 4⁻¹ ∧
      (law P HH)⁻¹ * ∫⁻ x in HH, (retTime shift HH x : ℝ≥0∞) ∂(law P) = 4 ∧
      (law P HT)⁻¹ * ∫⁻ x in HT, (retTime shift HT x : ℝ≥0∞) ∂(law P) = 4 ∧
      ∫⁻ x, (tosses HH x : ℝ≥0∞) ∂(law P) = 6 ∧
      ∫⁻ x, (tosses HT x : ℝ≥0∞) ∂(law P) = 4) := by
  refine ⟨fun P _ => shift_preserves P, fun P _ => shift_preserves P, fun P _ hP => die hP,
    fun P _ hP => ten_tosses hP, fun P _ hP => ?_⟩
  have e : ∀ w : Fin 2 → Bool, law P (piece w) = 4⁻¹ := fun w => by
    rw [fair_piece hP]; norm_num
  refine ⟨ten_heads hP, e _, e _, ?_, ?_, wait_HH hP, wait_HT hP⟩
  · rw [e, return_integral hP (by norm_num), inv_inv, mul_one]
  · rw [e, return_integral hP (by norm_num), inv_inv, mul_one]

end Arche.Lessons.Next.N14Return.LoadedCoin

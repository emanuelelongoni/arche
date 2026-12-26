import Arche.Lessons.Next.N14Return.MeanWait
import Arche.Lessons.Next.N14Return.SomeReturn

/-! The passenger and the timetable (`x.ana.recurrence.second-arrival`). -/

namespace Arche.Lessons.Next.N14Return.SecondArrival

open MeasureTheory Set Words MeanWait
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {A : Set X}

/-- Step 1. The integral of the first arrival is `b_1 + b_2 + ⋯`. -/
theorem lintegral_arr (hT : Measurable T) (hA : MeasurableSet A) :
    ∫⁻ x, (arrTime T A x : ℝ≥0∞) ∂μ = ∑' n, b μ T A (n + 1) := by
  rw [lintegral_time _ (measurableSet_lt_arrTime hT hA)]
  refine tsum_congr fun n => ?_
  simp only [lt_arrTime, b, outside, Nat.lt_succ_iff]

/-- Step 1. As almost every point visits `A`, `b_n` is the sum of the `a_m` with `m ≥ n`. -/
theorem b_eq_tail [IsFiniteMeasure μ] (h : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hv : ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ A) (n : ℕ) :
    b μ T A n = ∑' i, a μ T A (n + i) := by
  have h0 : μ (visitors T A)ᶜ = 0 := measure_eq_zero_iff_ae_notMem.2
    (hv.mono fun x hx hn => hn (mem_visitors.2 hx))
  rw [← tail_sum h hA n, h0, add_zero]

/-- Step 1. The double sum: each `f m` is counted once for each `n` with `1 ≤ n ≤ m`. -/
theorem double_sum (f : ℕ → ℝ≥0∞) : ∑' n, ∑' i, f (n + 1 + i) = ∑' m : ℕ, (m : ℝ≥0∞) * f m := by
  have h1 : ∀ n, ∑' i, f (n + 1 + i) = ∑' m, if n < m then f m else 0 := by
    intro n
    rw [← Summable.sum_add_tsum_nat_add' (f := fun m => if n < m then f m else 0) (k := n + 1)
      CompleteLattice.summable]
    rw [Finset.sum_eq_zero fun i hi => ite_eq_right (by simp at hi; omega), zero_add]
    exact tsum_congr fun i => by rw [ite_eq_left (by omega), add_comm]
  have h2 : ∀ m, ∑' n, (if n < m then f m else 0) = (m : ℝ≥0∞) * f m := by
    intro m
    rw [tsum_eq_sum (s := Finset.range m) fun n hn => ite_eq_right (by simpa using hn),
      Finset.sum_congr rfl fun n hn => ite_eq_left (by simpa using hn)]
    simp
  simp only [h1]
  rw [tsum_comm]
  simp only [h2]

/-- Step 1. For a finite `r` the sum of the `m` with `0 ≤ m < r` is `(r² - r)/2`. -/
theorem gauss {r : ℕ∞} (hr : r ≠ ⊤) :
    ∑' m : ℕ, (if (m : ℕ∞) < r then (m : ℝ≥0∞) else 0) = 2⁻¹ * ((r : ℝ≥0∞) ^ 2 - r) := by
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 hr
  rw [tsum_eq_sum (s := Finset.range k) fun n hn => ite_eq_right (by simpa using hn),
    Finset.sum_congr rfl fun n hn => ite_eq_left (by simpa using hn)]
  have h1 : ((∑ m ∈ Finset.range k, m : ℕ) : ℝ≥0∞) * 2 = (k : ℝ≥0∞) ^ 2 - k := by
    have : (∑ m ∈ Finset.range k, m) * 2 = k ^ 2 - k := by
      rw [Finset.sum_range_id_mul_two, Nat.mul_sub, mul_one, sq]
    rw [← Nat.cast_pow, ← ENNReal.natCast_sub, ← this]
    push_cast
    rfl
  simp only [ENat.toENNReal_coe]
  rw [← h1, mul_comm, mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  push_cast
  rfl

/-- Part (a). The difference `r² - r` is taken in `[0, ∞]`, where `r` is finite almost everywhere. -/
theorem part_a [IsFiniteMeasure μ] (h : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hv : ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ A) :
    ∫⁻ x, (arrTime T A x : ℝ≥0∞) ∂μ =
      2⁻¹ * ∫⁻ x in A, ((retTime T A x : ℝ≥0∞) ^ 2 - retTime T A x) ∂μ := by
  have hm := measurableSet_lt_retTime h.measurable hA
  calc ∫⁻ x, (arrTime T A x : ℝ≥0∞) ∂μ = ∑' n, ∑' i, a μ T A (n + 1 + i) := by
        rw [lintegral_arr h.measurable hA]
        exact tsum_congr fun n => b_eq_tail h hA hv (n + 1)
    _ = ∑' m : ℕ, (m : ℝ≥0∞) * a μ T A m := double_sum _
    _ = ∑' m : ℕ, ∫⁻ x in A, (if (m : ℕ∞) < retTime T A x then (m : ℝ≥0∞) else 0) ∂μ := by
        refine tsum_congr fun m => ?_
        have := lintegral_indicator_const (μ := μ.restrict A) (hm m) (m : ℝ≥0∞)
        rw [Measure.restrict_apply (hm m), inter_comm] at this
        rw [a, ← this]
        exact lintegral_congr fun x => by simp [indicator_apply]
    _ = ∫⁻ x in A, ∑' m : ℕ, (if (m : ℕ∞) < retTime T A x then (m : ℝ≥0∞) else 0) ∂μ :=
        (lintegral_tsum fun m =>
          (Measurable.ite (hm m) measurable_const measurable_const).aemeasurable).symm
    _ = ∫⁻ x in A, 2⁻¹ * ((retTime T A x : ℝ≥0∞) ^ 2 - retTime T A x) ∂μ := by
        have hfin := (ae_restrict_iff' hA).2 (first_half_of_poincare h hA).2.2
        exact lintegral_congr_ae (hfin.mono fun x hx => gauss hx.ne)
    _ = _ := lintegral_const_mul' _ _ (by simp)

/-- The minutes on a dial of ten, one step for each minute. -/
abbrev step : ZMod 10 → ZMod 10 := fun x => x + 1

open SomeReturn in
/-- Step 2. The mean wait on the dial, for buses at the two minutes `s` and `t`. -/
theorem two_buses {s t : ZMod 10} (hst : s ≠ t) {p q : ℕ}
    (hs : retTime step {s, t} s = p) (ht : retTime step {s, t} t = q) :
    ∫⁻ x, (arrTime step {s, t} x : ℝ≥0∞) ∂(cycleMeasure 10) =
      2⁻¹ * (10⁻¹ * (((p : ℝ≥0∞) ^ 2 - p) + ((q : ℝ≥0∞) ^ 2 - q))) := by
  have hv : ∀ x : ZMod 10, ∃ n : ℕ, step^[n] x ∈ ({s, t} : Set (ZMod 10)) := fun x =>
    ⟨(s - x).val, by rw [cycle_iterate, ZMod.natCast_zmod_val]; simp⟩
  have h1 : ∀ x : ZMod 10, cycleMeasure 10 {x} = 10⁻¹ := fun x => by simp [cycleMeasure]
  rw [part_a (cycle_preserves 10) MeasurableSet.of_discrete (Filter.Eventually.of_forall hv)]
  have hset : ({s, t} : Set (ZMod 10)) = (({s, t} : Finset (ZMod 10)) : Set (ZMod 10)) := by simp
  rw [hset, lintegral_finset, Finset.sum_pair hst, ← hset, hs, ht, h1, h1, ← add_mul, mul_comm (_ + _)]
  simp only [ENat.toENNReal_coe]

/-- Step 2, part (b): the return times are `1, 9` and `5, 5`, and the mean waits `3.6` and `2`. -/
theorem part_b :
    (retTime step {0, 1} 0 = 1 ∧ retTime step {0, 1} 1 = 9 ∧
      ∫⁻ x, (arrTime step {0, 1} x : ℝ≥0∞) ∂(SomeReturn.cycleMeasure 10) = ENNReal.ofReal 3.6) ∧
    (retTime step {0, 5} 0 = 5 ∧ retTime step {0, 5} 5 = 5 ∧
      ∫⁻ x, (arrTime step {0, 5} x : ℝ≥0∞) ∂(SomeReturn.cycleMeasure 10) = 2) := by
  have r1 : retTime step {0, 1} 0 = (1 : ℕ) := retTime_eq_coe.2
    ⟨by norm_num, by simp, fun i h1 h2 => by omega⟩
  have r2 : retTime step {0, 1} 1 = (9 : ℕ) := retTime_eq_coe.2
    ⟨by norm_num, Or.inl (by decide), fun i h1 h2 => by
      simp only [mem_insert_iff, mem_singleton_iff]; interval_cases i <;> decide⟩
  have r3 : retTime step {0, 5} 0 = (5 : ℕ) := retTime_eq_coe.2
    ⟨by norm_num, Or.inr (by simp only [mem_singleton_iff]; decide), fun i h1 h2 => by
      simp only [mem_insert_iff, mem_singleton_iff]; interval_cases i <;> decide⟩
  have r4 : retTime step {0, 5} 5 = (5 : ℕ) := retTime_eq_coe.2
    ⟨by norm_num, Or.inl (by decide), fun i h1 h2 => by
      simp only [mem_insert_iff, mem_singleton_iff]; interval_cases i <;> decide⟩
  have e1 : ((1 : ℕ) : ℝ≥0∞) ^ 2 - (1 : ℕ) = 0 := by simp
  have e9 : ((9 : ℕ) : ℝ≥0∞) ^ 2 - (9 : ℕ) = 72 :=
    ENNReal.sub_eq_of_eq_add (by simp) (by norm_num)
  have e5 : ((5 : ℕ) : ℝ≥0∞) ^ 2 - (5 : ℕ) = 20 :=
    ENNReal.sub_eq_of_eq_add (by simp) (by norm_num)
  refine ⟨⟨r1, r2, ?_⟩, r3, r4, ?_⟩
  · rw [two_buses (by decide) r1 r2, e1, e9, ← ENNReal.toReal_eq_toReal_iff' (by finiteness)
      (by finiteness)]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  · rw [two_buses (by decide) r3 r4, e5, ← ENNReal.toReal_eq_toReal_iff' (by finiteness)
      (by finiteness)]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add]

/-- The square of the distance of two elements of `[0, ∞]`. -/
theorem square_of_distance (f c : ℝ≥0∞) :
    f ^ 2 + c ^ 2 = 2 * c * f + ((f - c) + (c - f)) ^ 2 := by
  rcases le_total c f with hle | hle
  · rw [tsub_eq_zero_of_le hle, add_zero]
    nth_rewrite 1 2 [← add_tsub_cancel_of_le hle]
    ring
  · rw [tsub_eq_zero_of_le hle, zero_add]
    nth_rewrite 1 2 [← add_tsub_cancel_of_le hle]
    ring

/-- The inequality of Cauchy and Schwarz for `f · 1`, where `∫ f = 1`, with the case of equality.
Here `∫ f² = ∞` is allowed. -/
theorem cauchy_schwarz {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ≥0∞} (hf : Measurable f)
    (h0 : ν univ ≠ 0) (h1 : ∫⁻ x, f x ∂ν = 1) :
    (ν univ)⁻¹ ≤ ∫⁻ x, f x ^ 2 ∂ν ∧
    (∫⁻ x, f x ^ 2 ∂ν = (ν univ)⁻¹ ↔ ∃ c, ∀ᵐ x ∂ν, f x = c) := by
  set c := (ν univ)⁻¹ with hc
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  have hcν : c * ν univ = 1 := ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)
  have hmd : Measurable fun x => ((f x - c) + (c - f x)) ^ 2 := by fun_prop
  set D := ∫⁻ x, ((f x - c) + (c - f x)) ^ 2 ∂ν with hD
  have key : ∫⁻ x, f x ^ 2 ∂ν = c + D := by
    have h2 : ∫⁻ x, (f x ^ 2 + c ^ 2) ∂ν = ∫⁻ x, (2 * c * f x + ((f x - c) + (c - f x)) ^ 2) ∂ν :=
      lintegral_congr fun x => square_of_distance _ _
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hmd,
      lintegral_const_mul _ hf, h1, lintegral_const, sq c, mul_assoc c c, hcν, mul_one, mul_one,
      ← hD] at h2
    refine (ENNReal.add_left_inj hct).1 (h2.trans ?_)
    ring
  have hzero : D = 0 ↔ ∀ᵐ x ∂ν, f x = c := by
    rw [hD, lintegral_eq_zero_iff hmd]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
      add_eq_zero, tsub_eq_zero_iff_le]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  refine ⟨key ▸ le_self_add, ?_⟩
  have h3 : ∫⁻ x, f x ^ 2 ∂ν = c ↔ D = 0 := by
    rw [key]
    exact ⟨fun h => (ENNReal.add_right_inj hct).1 (h.trans (add_zero c).symm), fun h => by simp [h]⟩
  rw [h3, hzero]
  refine ⟨fun h => ⟨c, h⟩, fun ⟨d, hd⟩ => ?_⟩
  have h4 : d * ν univ = 1 := by rw [← lintegral_const, ← lintegral_congr_ae hd, h1]
  rwa [show c = d from (ENNReal.eq_inv_of_mul_eq_one_left h4).symm]

/-- Step 3, part (c). -/
theorem part_c [IsProbabilityMeasure μ] (h : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (ha : 0 < μ A) (hv : ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ A) :
    2⁻¹ * ((μ A)⁻¹ - 1) ≤ ∫⁻ x, (arrTime T A x : ℝ≥0∞) ∂μ ∧
    (∫⁻ x, (arrTime T A x : ℝ≥0∞) ∂μ = 2⁻¹ * ((μ A)⁻¹ - 1) ↔
      ∃ c : ℕ∞, ∀ᵐ x ∂μ, x ∈ A → retTime T A x = c) := by
  have hr := measurable_retTime h.measurable hA
  have h1 : ∫⁻ x in A, (retTime T A x : ℝ≥0∞) ∂μ = 1 := by
    have := measure_congr (Filter.eventuallyEqSet_univ.2 (hv.mono fun x hx => mem_visitors.2 hx))
    rw [measure_univ] at this
    rw [(mean_wait h hA).1]
    exact this
  have hU : (μ.restrict A) univ = μ A := by simp
  obtain ⟨hle, heq⟩ := cauchy_schwarz hr (by rw [hU]; exact ha.ne') h1
  rw [hU] at hle heq
  set H := ∫⁻ x, (arrTime T A x : ℝ≥0∞) ∂μ
  -- part (a), with the integral of the square alone
  have h2 : 2 * H + 1 = ∫⁻ x in A, (retTime T A x : ℝ≥0∞) ^ 2 ∂μ := by
    rw [show H = _ from part_a h hA hv, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp),
      one_mul, ← h1, ← lintegral_add_right _ hr]
    refine lintegral_congr fun x => tsub_add_cancel_of_le ?_
    have : (1 : ℝ≥0∞) ≤ retTime T A x := by exact_mod_cast one_le_retTime T A x
    simpa [sq] using mul_le_mul_left this (retTime T A x : ℝ≥0∞)
  have h3 : ∀ y z : ℝ≥0∞, y = 2⁻¹ * z ↔ 2 * y = z := fun y z => by
    constructor
    · rintro rfl
      rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    · rintro rfl
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  have hge : 1 ≤ (μ A)⁻¹ := ENNReal.one_le_inv.2 prob_le_one
  rw [← h2] at hle heq
  constructor
  · rw [(h3 H _).2 rfl]
    gcongr
    exact tsub_le_iff_right.2 hle
  · rw [h3, ← ENNReal.add_left_inj ENNReal.one_ne_top, tsub_add_cancel_of_le hge, heq]
    simp only [← ae_restrict_iff' hA]
    constructor
    · rintro ⟨c, hc⟩
      have : (ae (μ.restrict A)).NeBot := ae_neBot.2 (by simpa using ha.ne')
      obtain ⟨y, hy⟩ := hc.exists
      exact ⟨retTime T A y, hc.mono fun x hx => ENat.toENNReal_inj.1 (hx.trans hy.symm)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, hc.mono fun x hx => by rw [hx]⟩

/-- `x.ana.recurrence.second-arrival.solution` -/
theorem second_arrival [IsProbabilityMeasure μ] (h : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (ha : 0 < μ A) (hv : ∀ᵐ x ∂μ, ∃ n : ℕ, T^[n] x ∈ A) :
    -- (a)
    ∫⁻ x, (arrTime T A x : ℝ≥0∞) ∂μ =
      2⁻¹ * ∫⁻ x in A, ((retTime T A x : ℝ≥0∞) ^ 2 - retTime T A x) ∂μ ∧
    -- (b)
    ((retTime step {0, 1} 0 = 1 ∧ retTime step {0, 1} 1 = 9 ∧
      ∫⁻ x, (arrTime step {0, 1} x : ℝ≥0∞) ∂(SomeReturn.cycleMeasure 10) = ENNReal.ofReal 3.6) ∧
    (retTime step {0, 5} 0 = 5 ∧ retTime step {0, 5} 5 = 5 ∧
      ∫⁻ x, (arrTime step {0, 5} x : ℝ≥0∞) ∂(SomeReturn.cycleMeasure 10) = 2)) ∧
    -- (c)
    2⁻¹ * ((μ A)⁻¹ - 1) ≤ ∫⁻ x, (arrTime T A x : ℝ≥0∞) ∂μ ∧
    (∫⁻ x, (arrTime T A x : ℝ≥0∞) ∂μ = 2⁻¹ * ((μ A)⁻¹ - 1) ↔
      ∃ c : ℕ∞, ∀ᵐ x ∂μ, x ∈ A → retTime T A x = c) :=
  ⟨part_a h hA hv, part_b, part_c h hA ha hv⟩

end Arche.Lessons.Next.N14Return.SecondArrival

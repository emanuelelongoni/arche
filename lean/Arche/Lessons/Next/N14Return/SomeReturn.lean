import Arche.Lessons.Next.N14Return.Words
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.ZMod.Basic

/-! Some point is back soon (`ana.recurrence.some-return-soon`). -/

namespace Arche.Lessons.Next.N14Return.SomeReturn

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {A : Set X}

/-- Step 1. If `(k+1) a > 1`, two of the sets `A, T⁻¹(A), …, T⁻ᵏ(A)` meet in positive measure. -/
theorem step1 [IsProbabilityMeasure μ] (h : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    {k : ℕ} (hk : 1 < (k + 1 : ℕ) * μ A) :
    ∃ i j, i < j ∧ j ≤ k ∧ 0 < μ (T^[i] ⁻¹' A ∩ T^[j] ⁻¹' A) := by
  by_contra! hc
  have hd : (↑(Finset.range (k + 1)) : Set ℕ).Pairwise
      (AEDisjoint μ on fun i => T^[i] ⁻¹' A) := by
    have key : ∀ i j, i < j → j ≤ k → μ (T^[i] ⁻¹' A ∩ T^[j] ⁻¹' A) = 0 :=
      fun i j hij hj => nonpos_iff_eq_zero.1 (hc i j hij hj)
    intro i hi j hj hne
    simp only [Finset.coe_range, mem_Iio] at hi hj
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key i j hlt (by omega)
    · change μ _ = 0
      rw [inter_comm]
      exact key j i hlt (by omega)
  have hsum : μ (⋃ i ∈ Finset.range (k + 1), T^[i] ⁻¹' A) = (k + 1 : ℕ) * μ A := by
    rw [measure_biUnion_finset₀ hd fun i _ => ((h.iterate i).measurable hA).nullMeasurableSet]
    simp only [(h.iterate _).measure_preimage hA.nullMeasurableSet, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  exact absurd (hsum ▸ prob_le_one (μ := μ)) (not_le.2 hk)

/-- Step 2. The set of the points in `A` at the times `i` and `j` is `T⁻ⁱ(A ∩ T⁻⁽ʲ⁻ⁱ⁾(A))`. -/
theorem step2 (h : MeasurePreserving T μ μ) (hA : MeasurableSet A) {i j : ℕ} (hij : i < j) :
    μ (T^[i] ⁻¹' A ∩ T^[j] ⁻¹' A) = μ (A ∩ T^[j - i] ⁻¹' A) := by
  have : T^[i] ⁻¹' A ∩ T^[j] ⁻¹' A = T^[i] ⁻¹' (A ∩ T^[j - i] ⁻¹' A) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, ← iterate_add_apply, Nat.sub_add_cancel hij.le]
  rw [this, (h.iterate i).measure_preimage
    (hA.inter ((h.iterate _).measurable hA)).nullMeasurableSet]

/-- `ana.recurrence.some-return-soon.proof` -/
theorem some_return_soon [IsProbabilityMeasure μ] (h : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (ha : 0 < μ A) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ 1 / μ.real A ∧ 0 < μ (A ∩ T^[n] ⁻¹' A) := by
  have hr : 0 < μ.real A := ENNReal.toReal_pos ha.ne' (measure_ne_top μ A)
  set k := ⌊1 / μ.real A⌋₊ with hkdef
  have hk1 : (k : ℝ) ≤ 1 / μ.real A := Nat.floor_le (by positivity)
  have hk2 : 1 < ((k + 1 : ℕ) : ℝ) * μ.real A := by
    have := Nat.lt_floor_add_one (1 / μ.real A)
    rw [div_lt_iff₀ hr] at this
    push_cast
    exact this
  have hk : 1 < (k + 1 : ℕ) * μ A := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hk2)).2 hk2
  obtain ⟨i, j, hij, hj, hpos⟩ := step1 h hA hk
  refine ⟨j - i, by omega, le_trans ?_ hk1, step2 h hA hij ▸ hpos⟩
  exact_mod_cast (Nat.sub_le j i).trans hj

/-- `k` points of the measure `1/k` each. -/
noncomputable def cycleMeasure (k : ℕ) : Measure (ZMod k) := (k : ℝ≥0∞)⁻¹ • Measure.count

instance (k : ℕ) [NeZero k] : IsProbabilityMeasure (cycleMeasure k) := ⟨by
  simp [cycleMeasure, Measure.count_univ, ENat.card_eq_coe_fintype_card, ZMod.card,
    ENNReal.inv_mul_cancel, NeZero.ne k]⟩

theorem cycle_iterate (k n : ℕ) (x : ZMod k) : (fun y : ZMod k => y + 1)^[n] x = x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih]; push_cast; ring

/-- One step round the cycle preserves the measure. -/
theorem cycle_preserves (k : ℕ) :
    MeasurePreserving (fun x : ZMod k => x + 1) (cycleMeasure k) (cycleMeasure k) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  ext s _
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  simp only [cycleMeasure, smul_apply]
  congr 1
  rw [Measure.count_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete]
  exact congrArg _ (encard_preimage_of_bijective (Equiv.addRight (1 : ZMod k)).bijective s)

/-- The remark. On a cycle of `k` points a single point has the measure `1/k`, and it does not
meet itself before `k` steps. So the bound of the theorem cannot be improved in general. -/
theorem bound_is_reached (k : ℕ) [NeZero k] :
    cycleMeasure k {0} = (k : ℝ≥0∞)⁻¹ ∧
    (∀ n : ℕ, 1 ≤ n → n < k →
      cycleMeasure k ({0} ∩ (fun x : ZMod k => x + 1)^[n] ⁻¹' {0}) = 0) ∧
    0 < cycleMeasure k ({0} ∩ (fun x : ZMod k => x + 1)^[k] ⁻¹' {0}) := by
  have h0 : cycleMeasure k {0} = (k : ℝ≥0∞)⁻¹ := by simp [cycleMeasure]
  refine ⟨h0, fun n h1 hn => ?_, ?_⟩
  · have : ({0} ∩ (fun x : ZMod k => x + 1)^[n] ⁻¹' {0} : Set (ZMod k)) = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff, mem_preimage, cycle_iterate, mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl h
      rw [zero_add, ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd h1 h) (by omega)
    rw [this, measure_empty]
  · have : ({0} ∩ (fun x : ZMod k => x + 1)^[k] ⁻¹' {0} : Set (ZMod k)) = {0} := by
      ext x
      simp only [mem_inter_iff, mem_singleton_iff, mem_preimage, cycle_iterate,
        ZMod.natCast_self, add_zero, and_self]
    rw [this, h0]
    simp

end Arche.Lessons.Next.N14Return.SomeReturn

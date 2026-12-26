import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.Astra.AnaIntegrateAnalysis2.Mean

open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section

def cell (k i : ℕ) : Set ℝ :=
  Icc ((i : ℝ) / 2^k) (((i : ℝ)+1) / 2^k)

/-- One-based indexing. Round k starts at 2^k, with offsets i = 0,...,2^k−1.
Index zero simply duplicates the first term. -/
def f (n : ℕ) : ℝ → ℝ :=
  (cell (Nat.log 2 n) (n - 2^(Nat.log 2 n))).indicator (fun _ => 1)

lemma round_eq (k i : ℕ) (hi : i < 2^k) :
    f (2^k+i) = (cell k i).indicator (fun _ => 1) := by
  have lg : Nat.log 2 (2^k+i) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  simp [f, lg]

lemma index_lt (n : ℕ) : n - 2^(Nat.log 2 n) < 2^(Nat.log 2 n) := by
  have b := Nat.lt_pow_succ_log_self one_lt_two n
  rw [pow_succ] at b
  have : 0 < (2:ℕ)^(Nat.log 2 n) := by positivity
  omega

lemma subset_unit (k i : ℕ) (hi : i < 2^k) : cell k i ⊆ Icc (0:ℝ) 1 := by
  apply Icc_subset_Icc (by positivity)
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast Nat.succ_le_of_lt hi

lemma area (n : ℕ) :
    (∫ x in Icc (0:ℝ) 1, f n x) = 1 / 2^(Nat.log 2 n) := by
  unfold f
  rw [setIntegral_indicator (by exact measurableSet_Icc),
    inter_eq_right.mpr (subset_unit _ _ (index_lt n)), setIntegral_const,
    cell, Real.volume_real_Icc_of_le (by gcongr; linarith), smul_eq_mul, mul_one]
  ring

lemma shrinking : Tendsto (fun k : ℕ => (1:ℝ) / 2^k) atTop (𝓝 0) := by
  simp_rw [one_div, ← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma small : Tendsto (fun n => ∫ x in Icc (0:ℝ) 1, f n x) atTop (𝓝 0) := by
  simp_rw [area]
  exact shrinking.comp (tendsto_atTop.2 fun k =>
    (eventually_ge_atTop (2^k)).mono fun _ h => Nat.le_log_of_pow_le one_lt_two h)

lemma mem_cell (k i : ℕ) (x : ℝ) :
    x ∈ cell k i ↔ (i : ℝ) ≤ x * 2^k ∧ x * 2^k ≤ i + 1 := by
  rw [cell, mem_Icc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]

/-- Use the floor, capped at the last interval to include the endpoint 1. -/
lemma hit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (k : ℕ) :
    ∃ i < 2^k, f (2^k+i) x = 1 := by
  let y := x * (2:ℝ)^k
  have ny : 0 ≤ y := mul_nonneg hx.1 (by positivity)
  have cap : y ≤ (2:ℝ)^k := mul_le_of_le_one_left (by positivity) hx.2
  let i := min ⌊y⌋₊ (2^k - 1)
  have hi : i < 2^k := by
    have : 0 < (2:ℕ)^k := by positivity
    unfold i
    omega
  refine ⟨i,hi,?_⟩
  rw [round_eq k i hi]
  apply indicator_of_mem
  rw [mem_cell]
  constructor
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le ny)
  · change y ≤ (i : ℝ) + 1
    rcases le_total ⌊y⌋₊ (2^k-1) with a|a
    · simpa only [i,min_eq_left a] using (Nat.lt_floor_add_one y).le
    · apply cap.trans
      have : 0 < (2:ℕ)^k := by positivity
      exact_mod_cast (show 2^k ≤ i + 1 by unfold i; omega)

/-- A shared endpoint can belong to two cells. The floor and its
predecessor are the only possible indices. -/
lemma at_most_two (x : ℝ) (k : ℕ) :
    ((Finset.range (2^k)).filter (fun i => x ∈ cell k i)).card ≤ 2 := by
  let y := x * (2:ℝ)^k
  let m := ⌊y⌋₊
  apply le_trans (b := ({m,m-1} : Finset ℕ).card) (Finset.card_le_card ?_)
  · exact (Finset.card_insert_le _ _).trans (by simp)
  intro i hi
  obtain ⟨lo,up⟩ := (mem_cell k i x).mp (Finset.mem_filter.mp hi).2
  have a : i ≤ m := Nat.le_floor lo
  have b : m ≤ i+1 := by
    have ny : 0 ≤ y := (Nat.cast_nonneg i).trans lo
    exact_mod_cast (Nat.floor_le ny).trans up
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma miss (x : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ i < 2^k, f (2^k+i) x = 0 := by
  by_contra! h
  have e : (Finset.range (2^k)).filter (fun i => x ∈ cell k i) = Finset.range (2^k) := by
    refine Finset.filter_true_of_mem fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    by_contra no
    apply h i lt
    rw [round_eq k i lt, indicator_of_notMem no]
  have b := at_most_two x k
  rw [e,Finset.card_range] at b
  have a : (2:ℕ)^2 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  omega

lemma power_strict : StrictMono (fun k : ℕ => (2 : ℕ)^k) :=
  fun _ _ h => Nat.pow_lt_pow_right one_lt_two h

lemma repeated {x v : ℝ}
    (h : ∀ k : ℕ, 2 ≤ k → ∃ i < 2^k, f (2^k+i) x = v) :
    ∃ᶠ n in atTop, f n x = v := by
  refine frequently_atTop.2 fun n => ?_
  obtain ⟨i,_,e⟩ := h (n+2) (by omega)
  exact ⟨_,(show n ≤ n+2 by omega).trans ((power_strict.id_le _).trans (Nat.le_add_right _ _)),e⟩

lemma divergent {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (a : ℝ) :
    ¬ Tendsto (fun n => f n x) atTop (𝓝 a) := by
  intro lim
  have a0 : a = 0 := tendsto_nhds_unique_of_frequently_eq lim tendsto_const_nhds
    (repeated (miss x))
  have a1 : a = 1 := tendsto_nhds_unique_of_frequently_eq lim tendsto_const_nhds
    (repeated (fun k _ => hit hx k))
  exact zero_ne_one (a0.symm.trans a1)

lemma first {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k : ℕ => f (2^k) x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [shrinking.eventually (gt_mem_nhds hx)] with k hk
  have e := round_eq k 0 (by positivity)
  rw [Nat.add_zero] at e
  have out : x ∉ cell k 0 := by exact fun h => hk.not_ge (by simpa using h.2)
  rw [e,indicator_of_notMem out]

lemma conditions (n : ℕ) :
    Measurable (f n) ∧ (∀ x, 0 ≤ f n x) ∧ IntegrableOn (f n) (Icc 0 1) := by
  unfold f cell
  refine ⟨measurable_const.indicator measurableSet_Icc,
    fun x => indicator_nonneg (fun _ _ => zero_le_one) x, ?_⟩
  exact (integrable_const (1:ℝ)).indicator measurableSet_Icc

/-- ana.integrate.false-mean.witness. No point of the unit interval has
a limit along the full sequence. Along the first block of each round
there is convergence at every positive point, hence almost everywhere. -/
theorem witness :
    (∀ n, Measurable (f n) ∧ (∀ x, 0 ≤ f n x) ∧ IntegrableOn (f n) (Icc 0 1)) ∧
    (∀ k i : ℕ, i < 2^k → (∫ x in Icc (0:ℝ) 1, f (2^k+i) x) = 1 / 2^k) ∧
    Tendsto (fun n => ∫ x in Icc (0:ℝ) 1, f n x) atTop (𝓝 0) ∧
    (∀ x ∈ Icc (0:ℝ) 1, (∃ᶠ n in atTop, f n x = 1) ∧ (∃ᶠ n in atTop, f n x = 0) ∧
      ∀ a : ℝ, ¬ Tendsto (fun n => f n x) atTop (𝓝 a)) ∧
    (¬ ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), Tendsto (fun n => f n x) atTop (𝓝 0)) ∧
    StrictMono (fun k : ℕ => (2 : ℕ)^k) ∧
    (∀ x : ℝ, 0 < x → Tendsto (fun k : ℕ => f (2^k) x) atTop (𝓝 0)) ∧
    ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), Tendsto (fun k : ℕ => f (2^k) x) atTop (𝓝 0) := by
  refine ⟨conditions,?_,small,fun x hx =>
    ⟨repeated (fun k _ => hit hx k),repeated (miss x),divergent hx⟩,?_,power_strict,
    fun _ hx => first hx,?_⟩
  · intro k i hi
    have lg : Nat.log 2 (2^k+i) = k :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    rw [area,lg]
  · intro h
    have empty : ∀ᵐ _ ∂volume.restrict (Icc (0:ℝ) 1), False := by
      filter_upwards [h,ae_restrict_mem measurableSet_Icc] with x lim hx
      exact divergent hx 0 lim
    rw [ae_iff] at empty
    simpa [Real.volume_Icc] using empty
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume (0:ℝ))] with x hx hne
    exact first (lt_of_le_of_ne hx.1 (Ne.symm hne))

end
end Arche.Lessons.Astra.AnaIntegrateAnalysis2.Mean

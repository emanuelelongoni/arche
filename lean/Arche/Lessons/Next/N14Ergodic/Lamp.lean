import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
Arcs of the lengths `1, 1/2, 1/3, …` laid one after the other round the circle: the mean squares
of their indicator functions tend to `0`, and the functions converge to `0` at no point.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.Lamp

/-- `h_n = 1 + 1/2 + ⋯ + 1/n`. -/
def h (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)

/-- The arc of the points `x + ℤ` with `h_{n-1} ≤ x < h_n`. -/
def arc (n : ℕ) : Set UnitAddCircle := {p | ∃ x ∈ Ico (h (n - 1)) (h n), (x : UnitAddCircle) = p}

/-- The function `f_n`: `1` on the arc and `0` elsewhere. -/
def f (n : ℕ) : UnitAddCircle → ℝ := (arc n).indicator 1

lemma h_step {n : ℕ} (hn : 1 ≤ n) : h n = h (n - 1) + 1 / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [h, Finset.sum_range_succ, ← h, Nat.add_sub_cancel]
  push_cast; rfl

lemma inv_le_one' {n : ℕ} (hn : 1 ≤ n) : 1 / (n : ℝ) ≤ 1 :=
  (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast hn)

/-- A point of `[h_{n-1}, h_{n-1}+1)` lies on the arc exactly if it is smaller than `h_n`. -/
lemma mem_arc {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Ico (h (n - 1)) (h (n - 1) + 1)) :
    (x : UnitAddCircle) ∈ arc n ↔ x < h n := by
  constructor
  · rintro ⟨y, hy, e⟩
    have hy' : y ∈ Ico (h (n - 1)) (h (n - 1) + 1) :=
      ⟨hy.1, hy.2.trans_le (by linarith [h_step hn, inv_le_one' hn])⟩
    have : y = x := by
      have a := AddCircle.equivIco_coe_eq (p := (1 : ℝ)) hy'
      have b := AddCircle.equivIco_coe_eq (p := (1 : ℝ)) hx
      have c : ((y : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := e
      rw [c, b] at a
      exact (congrArg Subtype.val a).symm
    exact this ▸ hy.2
  · exact fun hlt => ⟨x, ⟨hx.1, hlt⟩, rfl⟩

lemma arc_meas {n : ℕ} (hn : 1 ≤ n) : MeasurableSet (arc n) := by
  have e : arc n = (fun p => ((AddCircle.measurableEquivIco (1 : ℝ) (h (n - 1)) p : ℝ))) ⁻¹'
      Iio (h n) := by
    ext p
    have m := (AddCircle.measurableEquivIco (1 : ℝ) (h (n - 1)) p).2
    have c : (((AddCircle.measurableEquivIco (1 : ℝ) (h (n - 1)) p : ℝ)) : UnitAddCircle) = p :=
      (AddCircle.measurableEquivIco (1 : ℝ) (h (n - 1))).symm_apply_apply p
    rw [mem_preimage, mem_Iio, ← mem_arc hn m, c]
  rw [e]
  exact (measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) _).measurable)
    measurableSet_Iio

/-- The arc has the length `1/n`. -/
lemma arc_length {n : ℕ} (hn : 1 ≤ n) : volume (arc n) = ENNReal.ofReal (1 / n) := by
  rw [← (UnitAddCircle.measurePreserving_mk (h (n - 1))).measure_preimage
    (arc_meas hn).nullMeasurableSet, ← restrict_Ico_eq_restrict_Ioc,
    Measure.restrict_apply (AddCircle.measurable_mk' (arc_meas hn))]
  have e : ((↑) : ℝ → UnitAddCircle) ⁻¹' arc n ∩ Ico (h (n - 1)) (h (n - 1) + 1)
      = Ico (h (n - 1)) (h n) := by
    ext x
    refine ⟨fun hx => ⟨hx.2.1, (mem_arc hn hx.2).1 hx.1⟩, fun hx => ?_⟩
    have hx' : x ∈ Ico (h (n - 1)) (h (n - 1) + 1) :=
      ⟨hx.1, hx.2.trans_le (by linarith [h_step hn, inv_le_one' hn])⟩
    exact ⟨(mem_arc hn hx').2 hx.2, hx'⟩
  rw [e, Real.volume_Ico, h_step hn, add_sub_cancel_left]

lemma arc_zero : arc 0 = ∅ := by simp [arc]

lemma f_meas (n : ℕ) : Measurable (f n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [f, arc_zero]
  · exact measurable_one.indicator (arc_meas hn)

lemma f_sq (n : ℕ) : (fun p => f n p ^ 2) = (arc n).indicator 1 := by
  ext p; by_cases hp : p ∈ arc n <;> simp [f, hp]

lemma f_int (n : ℕ) : Integrable (fun p => f n p ^ 2) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [f_sq, arc_zero]
  · rw [f_sq]; exact (integrable_const (1 : ℝ)).indicator (arc_meas hn)

/-- `∫ f_n² = 1/n`. -/
lemma mean_square {n : ℕ} (hn : 1 ≤ n) : ∫ p, f n p ^ 2 = 1 / n := by
  rw [f_sq, integral_indicator_one (arc_meas hn), Measure.real, arc_length hn,
    ENNReal.toReal_ofReal (by positivity)]

/-- The intervals `[h_{n-1}, h_n)` cover the numbers `≥ 0`. -/
lemma cover {y : ℝ} (hy : 0 ≤ y) : ∃ n, 1 ≤ n ∧ y ∈ Ico (h (n - 1)) (h n) := by
  classical
  have ex : ∃ n, y < h n :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop y).exists
  have p : 1 ≤ Nat.find ex := by
    by_contra c
    have z : Nat.find ex = 0 := by omega
    have := Nat.find_spec ex
    rw [z] at this
    simp only [h, Finset.range_zero, Finset.sum_empty] at this
    linarith
  exact ⟨Nat.find ex, p, not_lt.1 (Nat.find_min ex (by omega)), Nat.find_spec ex⟩

/-- Every point lies on infinitely many arcs. -/
lemma again (p : UnitAddCircle) : ∃ᶠ n in atTop, f n p = 1 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ (x : UnitAddCircle) = p :=
    ⟨_, (AddCircle.equivIco (1 : ℝ) 0 p).2.1, (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply p⟩
  -- the interval that contains `x + k`
  choose n n1 hn using fun k : ℕ => cover (add_nonneg hx k.cast_nonneg)
  have inj : Function.Injective n := by
    have key : ∀ k l, k < l → n k ≠ n l := fun k l hkl e => by
      have a := hn k
      have b := hn l
      rw [← e] at b
      have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
      linarith [a.1, b.2, h_step (n1 k), inv_le_one' (n1 k)]
    intro k l e
    rcases lt_trichotomy k l with c | c | c
    · exact absurd e (key _ _ c)
    · exact c
    · exact absurd e.symm (key _ _ c)
  refine Nat.frequently_atTop_iff_infinite.2 ((infinite_range_of_injective inj).mono ?_)
  rintro _ ⟨k, rfl⟩
  have : (x : UnitAddCircle) ∈ arc (n k) := ⟨x + k, hn k, by
    have : ((k : ℝ) : UnitAddCircle) = 0 := by
      have s := AddCircle.coe_nsmul (1 : ℝ) (n := k) (x := (1 : ℝ))
      rwa [AddCircle.coe_period, smul_zero, nsmul_eq_mul, mul_one] at s
    rw [AddCircle.coe_add, this, add_zero]⟩
  simp [f, this]

/-- `ana.orbit-means.false-mean-square.witness`. The functions `f_n` are measurable, their mean
squares are `1/n`, and at every point `f_n = 1` for infinitely many `n`. So the claim is false. -/
theorem lamp :
    (∀ n, Measurable (f n)) ∧ (∀ n, 1 ≤ n → ∫ p, f n p ^ 2 = 1 / n) ∧
    Tendsto (fun n => ∫ p, f n p ^ 2) atTop (𝓝 0) ∧
    (∀ p, (∃ᶠ n in atTop, f n p = 1) ∧ ¬Tendsto (fun n => f n p) atTop (𝓝 0)) ∧
    ¬∀ g : ℕ → UnitAddCircle → ℝ, (∀ n, Measurable (g n)) →
      (∀ n, Integrable fun p => g n p ^ 2) → Tendsto (fun n => ∫ p, g n p ^ 2) atTop (𝓝 0) →
      ∃ p, Tendsto (fun n => g n p) atTop (𝓝 0) := by
  have lim : Tendsto (fun n => ∫ p, f n p ^ 2) atTop (𝓝 0) := by
    refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using (mean_square hn).symm
  have no (p) : ¬Tendsto (fun n => f n p) atTop (𝓝 0) := fun t => by
    obtain ⟨n, h1, h2⟩ := ((again p).and_eventually (t.eventually_lt_const one_pos)).exists
    linarith
  refine ⟨f_meas, fun n hn => mean_square hn, lim, fun p => ⟨again p, no p⟩, fun H => ?_⟩
  obtain ⟨p, hp⟩ := H f f_meas f_int lim
  exact no p hp

lemma h_harmonic (n : ℕ) : h n = harmonic n := by
  simp [h, harmonic]

lemma below {m n : ℕ} (hmn : m < n) :
    (harmonic m : ℝ) - Real.log (m + 1) < harmonic n - Real.log (n + 1) :=
  Real.strictMono_eulerMascheroniSeq hmn

lemma above {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    (harmonic n : ℝ) - Real.log n < harmonic m - Real.log m := by
  have := Real.strictAnti_eulerMascheroniSeq' hmn
  rwa [Real.eulerMascheroniSeq', Real.eulerMascheroniSeq', ite_eq_right hm.ne',
    ite_eq_right (hm.trans hmn).ne'] at this

/-- The lamp is slow: `h_{1000000} = 14.39…`, so a million arcs go round fourteen times. -/
theorem slow : 14.39 < h 1000000 ∧ h 1000000 < 14.40 := by
  have lo : (6.814 : ℚ) < harmonic 511 := by decide +kernel
  have hi : harmonic 512 < (6.8166 : ℚ) := by decide +kernel
  have lo' : (6.814 : ℝ) < (harmonic 511 : ℚ) := by
    have e : ((6.814 : ℚ) : ℝ) = 6.814 := by norm_num
    exact e ▸ (Rat.cast_lt (K := ℝ)).2 lo
  have hi' : ((harmonic 512 : ℚ) : ℝ) < 6.8166 := by
    have e : ((6.8166 : ℚ) : ℝ) = 6.8166 := by norm_num
    exact e ▸ (Rat.cast_lt (K := ℝ)).2 hi
  have a := below (show 511 < 1000000 by norm_num)
  have b := above (show 0 < 512 by norm_num) (show 512 < 1000000 by norm_num)
  rw [show ((511 : ℕ) : ℝ) + 1 = 512 by norm_num,
    show ((1000000 : ℕ) : ℝ) + 1 = 1000001 by norm_num] at a
  rw [show ((512 : ℕ) : ℝ) = 512 by norm_num, show ((1000000 : ℕ) : ℝ) = 1000000 by norm_num] at b
  have l512 : Real.log 512 = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; norm_num
  have l6 : Real.log 1000000 = 20 * Real.log 2 - 2 * Real.log (128 / 125) := by
    have : (1000000 : ℝ) = 2 ^ 20 / (128 / 125) ^ 2 := by norm_num
    rw [this, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have l7 : Real.log 1000000 < Real.log 1000001 := Real.log_lt_log (by norm_num) (by norm_num)
  have u := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
  have v := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
  norm_num at u v
  rw [h_harmonic]
  generalize harmonic 1000000 = H at *
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- What is true: if the mean squares tend to `0`, some subsequence tends to `0` at almost every
point. -/
theorem some_subsequence {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : ℕ → X → ℝ}
    (hg : Tendsto (fun n => eLpNorm (g n) 2 μ) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂μ, Tendsto (fun k => g (s k) x) atTop (𝓝 0) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (g := 0) two_ne_zero
    (by simpa using hg)).exists_seq_tendsto_ae

/-- For the lamp the powers of two will do: at almost every point only finitely many of the
functions `f_1, f_2, f_4, f_8, …` are not `0`. -/
theorem powers_of_two : ∀ᵐ p : UnitAddCircle, ∀ᶠ k in atTop, f (2 ^ k) p = 0 := by
  have fin : ∑' k : ℕ, volume (arc (2 ^ k)) ≠ ∞ := by
    have e (k : ℕ) : volume (arc (2 ^ k)) = ENNReal.ofReal ((1 / 2) ^ k) := by
      rw [arc_length Nat.one_le_two_pow]; push_cast; rw [one_div_pow]
    simp only [e]
    exact summable_geometric_two.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem fin] with p hp
  filter_upwards [hp] with k hk
  simp [f, hk]

end Arche.Lessons.Next.N14Ergodic.Lamp

import Mathlib.Probability.CDF
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace Arche.Lessons.Statistics.Uniform

/-- The left value `F(t-) = P(Y < t)` of the distribution function of a real law. -/
def left (ν : Measure ℝ) (t : ℝ) : ℝ := ν.real (Iio t)

/-- The greatest distance of two distribution functions. -/
def dist (ρ ν : Measure ℝ) : ℝ := ⨆ t, |cdf ρ t - cdf ν t|

/-- The point where the height `i/j` is reached. -/
def grid (ν : Measure ℝ) (j i : ℕ) : ℝ := sInf {t | (i : ℝ) / j ≤ cdf ν t}

/-- All points of all grids. -/
def points (ν : Measure ℝ) : Set ℝ := {x | ∃ j i : ℕ, 1 ≤ i ∧ i < j ∧ x = grid ν j i}

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

lemma left_tendsto (t : ℝ) : Tendsto (cdf ν) (𝓝[<] t) (𝓝 (left ν t)) := by
  have e : left ν t = Function.leftLim (cdf ν) t := by
    have h : ν.real (Iio t) = (cdf ν).measure.real (Iio t) := by rw [measure_cdf]
    have nn : 0 ≤ Function.leftLim (cdf ν) t :=
      (cdf_nonneg ν (t - 1)).trans ((monotone_cdf ν).le_leftLim (by linarith))
    rw [left, h, measureReal_def, StieltjesFunction.measure_Iio _ (tendsto_cdf_atBot ν), sub_zero,
      ENNReal.toReal_ofReal nn]
  rw [e]
  exact (monotone_cdf ν).tendsto_leftLim t

lemma left_le (t : ℝ) : left ν t ≤ cdf ν t := by
  rw [cdf_eq_real]; exact measureReal_mono Iio_subset_Iic_self

lemma le_left {s t : ℝ} (h : s < t) : cdf ν s ≤ left ν t := by
  rw [cdf_eq_real]; exact measureReal_mono (Iic_subset_Iio.mpr h)

/-- Step 1. The grid of equal steps in height. -/
lemma grid_spec {j : ℕ} (hj : 2 ≤ j) :
    (∀ i k, 1 ≤ i → i ≤ k → k < j → grid ν j i ≤ grid ν j k) ∧
    ∀ i, 1 ≤ i → i < j → left ν (grid ν j i) ≤ i / j ∧ (i : ℝ) / j ≤ cdf ν (grid ν j i) := by
  have j0 : (0 : ℝ) < j := by positivity
  have ne (i : ℕ) (h : i < j) : {t | (i : ℝ) / j ≤ cdf ν t}.Nonempty := by
    have : (i : ℝ) / j < 1 := (div_lt_one j0).mpr (by exact_mod_cast h)
    exact (((tendsto_cdf_atTop ν).eventually_const_lt this).exists).imp fun _ h => le_of_lt h
  have bd (i : ℕ) (h : 1 ≤ i) : BddBelow {t | (i : ℝ) / j ≤ cdf ν t} := by
    have : 0 < (i : ℝ) / j := by positivity
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const this).exists
    refine ⟨b, fun t ht => ?_⟩
    by_contra k
    exact (((monotone_cdf ν) (not_le.mp k).le).trans_lt hb).not_ge ht
  refine ⟨fun i k hi hk kj => csInf_le_csInf (bd i hi) (ne k kj) fun t ht => ?_,
    fun i hi ij => ⟨?_, ?_⟩⟩
  · exact le_trans (by gcongr) (show (k : ℝ) / j ≤ cdf ν t from ht)
  · apply le_of_tendsto (left_tendsto ν _)
    filter_upwards [self_mem_nhdsWithin] with t ht
    by_contra k
    exact (show t < grid ν j i from ht).not_ge (csInf_le (bd i hi) (not_le.mp k).le)
  · have r : Tendsto (cdf ν) (𝓝[>] grid ν j i) (𝓝 (cdf ν (grid ν j i))) :=
      ((cdf ν).right_continuous _).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    apply ge_of_tendsto r
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨s, hs, st⟩ := exists_lt_of_csInf_lt (ne i ij) (show grid ν j i < t from ht)
    exact le_trans hs (monotone_cdf ν st.le)

/-- Step 2, the estimate between two points of a grid. -/
lemma between (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {j : ℕ} (hj : 2 ≤ j) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, 1 ≤ i → i < j → |cdf ρ (grid ν j i) - cdf ν (grid ν j i)| ≤ ε ∧
      |left ρ (grid ν j i) - left ν (grid ν j i)| ≤ ε) (t : ℝ) :
    |cdf ρ t - cdf ν t| ≤ 1 / j + ε := by
  have j0 : (0 : ℝ) < j := by positivity
  have g := (grid_spec ν hj).2
  classical
  let i := Nat.findGreatest (fun i => i = 0 ∨ grid ν j i ≤ t) (j - 1)
  have ile : i ≤ j - 1 := Nat.findGreatest_le _
  have lo : i = 0 ∨ grid ν j i ≤ t :=
    Nat.findGreatest_spec (P := fun i => i = 0 ∨ grid ν j i ≤ t) (Nat.zero_le _) (Or.inl rfl)
  have hi : i = j - 1 ∨ t < grid ν j (i + 1) := by
    by_cases k : i = j - 1
    · exact Or.inl k
    · right
      by_contra c
      exact Nat.findGreatest_is_greatest (P := fun i => i = 0 ∨ grid ν j i ≤ t)
        (Nat.lt_succ_self i) (by omega) (Or.inr (not_lt.mp c))
  -- The heights of both functions at `t`.
  have F1 : (i : ℝ) / j ≤ cdf ν t := by
    rcases lo with k | k
    · simpa [k] using cdf_nonneg ν t
    · by_cases z : i = 0
      · simpa [z] using cdf_nonneg ν t
      · exact (g i (by omega) (by omega)).2.trans (monotone_cdf ν k)
  have G1 : (i : ℝ) / j - ε ≤ cdf ρ t := by
    by_cases z : i = 0
    · simpa [z] using (neg_nonpos.mpr hε).trans (cdf_nonneg ρ t)
    · have k := lo.resolve_left z
      have a := (abs_le.mp (h i (by omega) (by omega)).1).1
      linarith [(g i (by omega) (by omega)).2, monotone_cdf ρ k]
  have F2 : cdf ν t ≤ (i + 1 : ℕ) / j := by
    rcases hi with k | k
    · rw [show i + 1 = j by omega, div_self j0.ne']; exact cdf_le_one ν t
    · by_cases z : i + 1 = j
      · rw [z, div_self j0.ne']; exact cdf_le_one ν t
      · exact (le_left ν k).trans (g (i + 1) (by omega) (by omega)).1
  have G2 : cdf ρ t ≤ (i + 1 : ℕ) / j + ε := by
    by_cases z : i + 1 = j
    · rw [z, div_self j0.ne']; linarith [cdf_le_one ρ t]
    · have k := hi.resolve_left (by omega)
      have a := (abs_le.mp (h (i + 1) (by omega) (by omega)).2).2
      linarith [le_left ρ k, (g (i + 1) (by omega) (by omega)).1]
  rw [Nat.cast_add, Nat.cast_one, add_div] at F2 G2
  rw [abs_le]
  constructor <;> linarith

omit [IsProbabilityMeasure ν] in
lemma dist_nonneg (ρ : Measure ℝ) : 0 ≤ dist ρ ν := Real.iSup_nonneg fun _ => abs_nonneg _

omit [IsProbabilityMeasure ν] in
/-- Every single distance is at most the supremum. -/
lemma le_dist (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
    |cdf ρ t - cdf ν t| ≤ dist ρ ν := by
  refine le_ciSup (f := fun t => |cdf ρ t - cdf ν t|) ⟨1, ?_⟩ t
  rintro _ ⟨s, rfl⟩
  exact abs_le.mpr ⟨by linarith [cdf_nonneg ρ s, cdf_le_one ν s],
    by linarith [cdf_le_one ρ s, cdf_nonneg ν s]⟩

/-- Step 2. Convergence at the points of the grids, with left values, is uniform convergence. -/
lemma uniform_of_points (ρ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ρ n)]
    (h : ∀ t ∈ points ν, Tendsto (fun n => cdf (ρ n) t) atTop (𝓝 (cdf ν t)) ∧
      Tendsto (fun n => left (ρ n) t) atTop (𝓝 (left ν t))) :
    Tendsto (fun n => dist (ρ n) ν) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  let j := m + 2
  have j0 : (0 : ℝ) < j := by positivity
  have small : 2 / (j : ℝ) < δ := by
    rw [div_lt_comm₀ j0 hδ]
    exact hm.trans (by simp only [j]; push_cast; linarith)
  have ev : ∀ᶠ n in atTop, ∀ i ∈ Finset.Ico 1 j,
      |cdf (ρ n) (grid ν j i) - cdf ν (grid ν j i)| < 1 / j ∧
      |left (ρ n) (grid ν j i) - left ν (grid ν j i)| < 1 / j := by
    rw [Filter.eventually_all_finset]
    intro i hi
    obtain ⟨a, b⟩ := Finset.mem_Ico.mp hi
    obtain ⟨c, d⟩ := h _ ⟨j, i, a, b, rfl⟩
    have p : (0 : ℝ) < 1 / j := by positivity
    exact (Metric.tendsto_nhds.mp c _ p).and (Metric.tendsto_nhds.mp d _ p)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg ν _)]
  refine lt_of_le_of_lt (ciSup_le fun t => ?_) small
  have := between ν (ρ n) (j := j) (by omega) (ε := 1 / j) (by positivity) (fun i a b =>
    have k := hN n hn.le i (Finset.mem_Ico.mpr ⟨a, b⟩); ⟨k.1.le, k.2.le⟩) t
  exact this.trans_eq (by ring)

/-- Step 3. For a continuous limit the left values converge as well. -/
lemma left_converges (cont : Continuous (cdf ν)) (ρ : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (ρ n)]
    (h : ∀ t, Tendsto (fun n => cdf (ρ n) t) atTop (𝓝 (cdf ν t))) (t : ℝ) :
    Tendsto (fun n => left (ρ n) t) atTop (𝓝 (left ν t)) := by
  have e : left ν t = cdf ν t :=
    tendsto_nhds_unique (left_tendsto ν t) (cont.continuousAt.mono_left nhdsWithin_le_nhds)
  rw [e]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨s, hs, st⟩ := (((cont.continuousAt.mono_left nhdsWithin_le_nhds).eventually_const_lt
      ha).and (self_mem_nhdsWithin (s := Iio t))).exists
    filter_upwards [(h s).eventually_const_lt hs] with n hn
    exact hn.trans_le (le_left (ρ n) st)
  · intro b hb
    filter_upwards [(h t).eventually_lt_const hb] with n hn
    exact (left_le (ρ n) t).trans_lt hn

/-- Part (b), Pólya's theorem. -/
lemma polya (cont : Continuous (cdf ν)) (ρ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ρ n)]
    (h : ∀ t, Tendsto (fun n => cdf (ρ n) t) atTop (𝓝 (cdf ν t))) :
    Tendsto (fun n => dist (ρ n) ν) atTop (𝓝 0) :=
  uniform_of_points ν ρ fun t _ => ⟨h t, left_converges ν cont ρ h t⟩

omit [IsProbabilityMeasure ν] in
lemma points_countable : (points ν).Countable := by
  apply (countable_range fun q : ℕ × ℕ => grid ν q.1 q.2).mono
  rintro _ ⟨j, i, _, _, rfl⟩
  exact ⟨(j, i), rfl⟩

/-- prob.statistics.uniform.proof. Parts (a) and (b), through the grid of equal heights. -/
theorem uniform :
    (∃ D : Set ℝ, D.Countable ∧ ∀ ρ : ℕ → Measure ℝ, (∀ n, IsProbabilityMeasure (ρ n)) →
      (∀ t ∈ D, Tendsto (fun n => cdf (ρ n) t) atTop (𝓝 (cdf ν t)) ∧
        Tendsto (fun n => left (ρ n) t) atTop (𝓝 (left ν t))) →
      Tendsto (fun n => ⨆ t, |cdf (ρ n) t - cdf ν t|) atTop (𝓝 0)) ∧
    (Continuous (cdf ν) → ∀ ρ : ℕ → Measure ℝ, (∀ n, IsProbabilityMeasure (ρ n)) →
      (∀ t, Tendsto (fun n => cdf (ρ n) t) atTop (𝓝 (cdf ν t))) →
      Tendsto (fun n => ⨆ t, |cdf (ρ n) t - cdf ν t|) atTop (𝓝 0)) :=
  ⟨⟨points ν, points_countable ν, fun ρ _ h => uniform_of_points ν ρ h⟩,
    fun cont ρ _ h => polya ν cont ρ h⟩

end Arche.Lessons.Statistics.Uniform

import Arche.Lessons.MeasureTheory.BorelCantelli

/-!
# Without a mean the averages do not settle

The variables are numbered from `0`: `X i` is the variable with the number `i + 1` of the prose.
The sum `S n` is the sum of the first `n` variables, as in the prose.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Averages.NoMean
open _root_.MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Arche.Lessons.MeasureTheory.BorelCantelli (often infiniteSum)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- The sum of the first `n` variables. -/
def S (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, X i ω

/-! ## Step 1: large results happen again and again -/

/-- The event `|X_n| ≥ K n`, for the variable with the number `n = i + 1`. -/
def large (X : ℕ → Ω → ℝ) (K : ℕ) (i : ℕ) : Set Ω := {ω | (K : ℝ) * (i + 1) ≤ |X i ω|}

/-- The number of integers `n ≥ 1` with `n ≤ z` is at least `z - 1`. -/
lemma count (z : ℝ) : ENNReal.ofReal z ≤
    (∑' i : ℕ, {t : ℝ | (i : ℝ) + 1 ≤ t}.indicator (fun _ => (1 : ℝ≥0∞)) z) + 1 := by
  have h1 : ENNReal.ofReal z ≤ (⌊z⌋₊ : ℝ≥0∞) + 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) one_pos.le]
    exact ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one z).le
  refine h1.trans (add_le_add_left ?_ 1)
  refine le_trans (le_of_eq ?_) (sum_le_tsum (Finset.range ⌊z⌋₊))
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun i hi => ?_]
  · simp
  · refine indicator_of_mem (s := {t : ℝ | (i : ℝ) + 1 ≤ t}) ?_ _
    have := (Nat.le_floor_iff' (Nat.succ_ne_zero i)).1 (Finset.mem_range.1 hi)
    simpa using this

omit [IsProbabilityMeasure P] in
lemma measurable_large (hm : ∀ i, Measurable (X i)) (K i : ℕ) : MeasurableSet (large X K i) :=
  measurableSet_le measurable_const (hm i).abs

/-- `∑ P(|X_n| ≥ K n) = ∑ P(Z ≥ n) ≥ E(Z) - 1 = ∞`, where `Z = |X_1| / K`. -/
lemma sum_large (hm : ∀ i, Measurable (X i)) (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hinf : ∫⁻ ω, ENNReal.ofReal |X 0 ω| ∂P = ∞) {K : ℕ} (hK : 1 ≤ K) :
    ∑' i, P (large X K i) = ∞ := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  let Z : Ω → ℝ := fun ω => |X 0 ω| / K
  have mZ : Measurable Z := (hm 0).abs.div_const _
  -- the variables have the same law
  have same (i : ℕ) : P (large X K i) = P {ω | (i : ℝ) + 1 ≤ Z ω} := by
    have k := (hd i).measure_mem_eq (s := {t : ℝ | (K : ℝ) * (i + 1) ≤ |t|})
      (measurableSet_le measurable_const measurable_id.abs)
    refine k.trans (congrArg P ?_)
    ext ω
    change (K : ℝ) * (i + 1) ≤ |X 0 ω| ↔ (i : ℝ) + 1 ≤ |X 0 ω| / K
    rw [le_div_iff₀ K0, mul_comm]
  -- the expectation of `Z` is infinite
  have EZ : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P = ∞ := by
    have e (ω : Ω) : ENNReal.ofReal (Z ω) = ENNReal.ofReal |X 0 ω| * ENNReal.ofReal (K : ℝ)⁻¹ := by
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]; rfl
    simp_rw [e]
    rw [lintegral_mul_const _ (hm 0).abs.ennreal_ofReal, hinf, ENNReal.top_mul]
    exact (ENNReal.ofReal_pos.2 (inv_pos.2 K0)).ne'
  -- the expectation of a sum of nonnegative variables is the sum of the expectations
  have mE (i : ℕ) : MeasurableSet {ω | (i : ℝ) + 1 ≤ Z ω} := measurableSet_le measurable_const mZ
  have sum : ∫⁻ ω, ∑' i : ℕ, {ω | (i : ℝ) + 1 ≤ Z ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P =
      ∑' i, P (large X K i) := by
    rw [lintegral_tsum fun i => (measurable_const.indicator (mE i)).aemeasurable]
    exact tsum_congr fun i => by rw [same, lintegral_indicator_const (mE i), one_mul]
  have bound : ∞ ≤ (∑' i, P (large X K i)) + 1 := by
    rw [← EZ, ← sum]
    refine (lintegral_mono fun ω => count (Z ω)).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp only [lintegral_const, measure_univ, mul_one]
    exact le_rfl
  simpa using top_le_iff.1 bound

/-- Step 1. Almost surely `|X_n| ≥ K n` for infinitely many `n`: for every `m` there is one with
`i ≥ m`. -/
lemma large_often (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hinf : ∫⁻ ω, ENNReal.ofReal |X 0 ω| ∂P = ∞) {K : ℕ} (hK : 1 ≤ K) :
    ∀ᵐ ω ∂P, ∀ m, ∃ i ≥ m, (K : ℝ) * (i + 1) ≤ |X i ω| := by
  have ind : iIndepSet (large X K) P := by
    refine (iIndepSet_iff_meas_biInter fun i => measurable_large hm K i).2 fun s => ?_
    exact hi.meas_biInter fun i _ => ⟨{t : ℝ | (K : ℝ) * (i + 1) ≤ |t|},
      measurableSet_le measurable_const measurable_id.abs, rfl⟩
  have div : ¬ Summable fun i => P.real (large X K i) := fun h => by
    refine h.tsum_ofReal_ne_top (Eq.trans (tsum_congr fun i => ?_) (sum_large hm hd hinf hK))
    exact ofReal_measureReal (measure_ne_top P _)
  have one := infiniteSum (fun i => measurable_large hm K i) ind div
  have mo : MeasurableSet (often (large X K)) :=
    .iInter fun _ => .iUnion fun _ => measurable_large hm K _
  filter_upwards [(mem_ae_iff_prob_eq_one mo).2 one] with ω hω m
  obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hω m)
  exact ⟨k + m, by omega, hk⟩

/-! ## Step 2: they show in the average -/

omit [MeasurableSpace Ω] in
/-- If `n ≥ 2` and `|X_n| ≥ K n`, then one of the averages of the numbers `n` and `n - 1` has an
absolute value of at least `K / 2`. -/
lemma shows (K : ℕ) (ω : Ω) {i : ℕ} (h1 : 1 ≤ i) (h : (K : ℝ) * (i + 1) ≤ |X i ω|) :
    ∃ n ≥ 1, (K : ℝ) / 2 ≤ |S X n ω| / n := by
  have e : X i ω = S X (i + 1) ω - S X i ω := by simp [S, Finset.sum_range_succ]
  have tri : |X i ω| ≤ |S X (i + 1) ω| + |S X i ω| := by rw [e]; exact abs_sub _ _
  have i0 : (0 : ℝ) < i := by exact_mod_cast h1
  have K0 : (0 : ℝ) ≤ K := by positivity
  rcases le_total ((K : ℝ) * (i + 1) / 2) |S X (i + 1) ω| with c | c
  · refine ⟨i + 1, by omega, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  · refine ⟨i, h1, ?_⟩
    rw [le_div_iff₀ i0]
    nlinarith

/-- Certifies `prob.averages.no-mean.proof`. For independent variables with one law and with
`E(|X_1|) = ∞`, almost surely the numbers `|S_n| / n`, `n ≥ 1`, are unbounded, and almost surely
the averages `S_n / n` do not converge to a real number. -/
theorem no_mean (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hinf : ∫⁻ ω, ENNReal.ofReal |X 0 ω| ∂P = ∞) :
    (∀ᵐ ω ∂P, ∀ B : ℝ, ∃ n ≥ 1, B < |S X n ω| / n) ∧
    ∀ᵐ ω ∂P, ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => S X n ω / n) atTop (𝓝 l) := by
  have main : ∀ᵐ ω ∂P, ∀ B : ℝ, ∃ n ≥ 1, B < |S X n ω| / n := by
    -- all integers `K ≥ 1` at once
    have all : ∀ᵐ ω ∂P, ∀ K : ℕ, ∃ n ≥ 1, ((K + 1 : ℕ) : ℝ) / 2 ≤ |S X n ω| / n := by
      refine ae_all_iff.2 fun K => ?_
      filter_upwards [large_often hm hi hd hinf (Nat.le_add_left 1 K)] with ω hω
      obtain ⟨i, h1, h⟩ := hω 1
      exact shows (K + 1) ω h1 h
    filter_upwards [all] with ω hω B
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * B)
    obtain ⟨n, hn, h⟩ := hω K
    refine ⟨n, hn, lt_of_lt_of_le ?_ h⟩
    push_cast
    linarith
  refine ⟨main, ?_⟩
  filter_upwards [main] with ω hω
  rintro ⟨l, hl⟩
  -- a sequence that converges to a real number is bounded
  obtain ⟨B, hB⟩ := hl.abs.bddAbove_range
  obtain ⟨n, _, h⟩ := hω B
  have := hB ⟨n, rfl⟩
  simp only [abs_div, Nat.abs_cast] at this
  linarith

end Arche.Lessons.Next.N12Averages.NoMean

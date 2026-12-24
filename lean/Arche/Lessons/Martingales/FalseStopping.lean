import Arche.Lessons.Martingales.Stopping
import Arche.Lessons.Martingales.SharedDraws

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
noncomputable section
namespace Arche.Lessons.Martingales.FalseStopping
open Stopping SharedDraws
open LimitTheorems.Martingale (UI tailMean)

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ε : ℕ → Ω → ℝ}

/-- Independent signs, each `1` or `-1` with probability `1/2`. The sign of the round `n+1` is
`ε n`. -/
structure Signs (μ : Measure Ω) (ε : ℕ → Ω → ℝ) : Prop where
  meas : ∀ n, Measurable (ε n)
  indep : iIndepFun ε μ
  values : ∀ n ω, ε n ω = 1 ∨ ε n ω = -1
  plus : ∀ n, μ.real {ω | ε n ω = 1} = 1/2
  minus : ∀ n, μ.real {ω | ε n ω = -1} = 1/2

/-- The fortune after `n` rounds, with the stake `2^k` in the round `k+1`. -/
def fortune (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ range n, 2^k * ε k ω

/-- The first round that is won, or `∞`. -/
def win (ε : ℕ → Ω → ℝ) : Ω → WithTop ℕ := first fun n => {ω | 1 ≤ n ∧ ε (n-1) ω = 1}

omit M in
lemma lt_win {ω : Ω} {n : ℕ} : WithTop.some n < win ε ω ↔ ∀ k < n, ε k ω ≠ 1 := by
  refine lt_first.trans ⟨fun h k hk e => h (k+1) hk ⟨by omega, by simpa using e⟩, ?_⟩
  rintro h m hm ⟨h₁, h₂⟩
  exact h (m-1) (by omega) h₂

namespace Signs

lemma fair (h : Signs μ ε) (n : ℕ) : ∫ ω, ε n ω ∂μ = 0 := by
  have hp : MeasurableSet {ω | ε n ω = 1} := h.meas n (measurableSet_singleton 1)
  have hq : MeasurableSet {ω | ε n ω = -1} := h.meas n (measurableSet_singleton (-1))
  have e : ε n = fun ω => {ω | ε n ω = 1}.indicator (fun _ => (1:ℝ)) ω -
      {ω | ε n ω = -1}.indicator (fun _ => (1:ℝ)) ω := by
    ext ω
    rcases h.values n ω with v | v <;> norm_num [v]
  rw [e, integral_sub ((integrable_const _).indicator hp) ((integrable_const _).indicator hq),
    integral_indicator hp, integral_indicator hq]
  simp only [setIntegral_const, h.plus, h.minus, sub_self]

/-- The game is fair. -/
lemma martingale (h : Signs μ ε) : MeasureTheory.Martingale (fortune ε) (past h.meas) μ := by
  have hi (n) : Integrable (ε n) μ := (integrable_const (1:ℝ)).mono'
    (h.meas n).aestronglyMeasurable (ae_of_all _ fun ω => by
      rcases h.values n ω with v | v <;> simp [v])
  have ad (n) : StronglyMeasurable[past h.meas n] (fortune ε n) := by
    refine Measurable.stronglyMeasurable ?_
    exact Finset.measurable_fun_sum _ fun k hk =>
      (past_measurable h.meas (mem_range.mp hk)).const_mul _
  have int (n) : Integrable (fortune ε n) μ := integrable_finsetSum _ fun k _ => (hi k).const_mul _
  refine martingale_nat ad int fun n => ?_
  have e : fortune ε (n+1) = fortune ε n + (2^n : ℝ) • ε n := by
    ext ω; simp [fortune, sum_range_succ]
  have own := condExp_of_stronglyMeasurable ((past h.meas).le n) (ad n) (int n)
  have sum := condExp_add (int n) ((hi n).smul (2^n : ℝ)) (past h.meas n)
  rw [own] at sum
  rw [e]
  filter_upwards [sum, condExp_smul (μ := μ) (2^n : ℝ) (ε n) (past h.meas n),
    next_mean h.meas h.indep n measurable_id] with ω h₁ h₂ h₃
  have h₃ : (μ[ε n | past h.meas n]) ω = 0 := h₃.trans (h.fair n)
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, smul_zero, add_zero]

omit [IsProbabilityMeasure μ] in
lemma stops (h : Signs μ ε) : IsStoppingTime (past h.meas) (win ε) := by
  refine first_stopping fun n => ?_
  rcases Nat.eq_zero_or_pos n with z | z
  · have : {ω | 1 ≤ n ∧ ε (n-1) ω = 1} = ∅ := by ext; simp [z]
    rw [this]
    exact @MeasurableSet.empty _ (past h.meas n)
  · have : {ω | 1 ≤ n ∧ ε (n-1) ω = 1} = ε (n-1) ⁻¹' {1} := by
      ext ω; simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => h.2, fun h => ⟨z, h⟩⟩
    rw [this]
    exact past_measurable h.meas (by omega : n - 1 < n) (measurableSet_singleton 1)

/-- One waits longer than `n` rounds with the probability `2^(-n)`. -/
lemma waits (h : Signs μ ε) (n : ℕ) : μ {ω | WithTop.some n < win ε ω} = 2⁻¹ ^ n := by
  have e : {ω | WithTop.some n < win ε ω} = ⋂ k ∈ range n, ε k ⁻¹' {-1} := by
    ext ω
    simp only [Set.mem_ofPred, lt_win, Set.mem_iInter, mem_range, Set.mem_preimage,
      Set.mem_singleton_iff]
    refine forall₂_congr fun k _ => ⟨fun hn => (h.values k ω).resolve_left hn, fun hv => ?_⟩
    rw [hv]; norm_num
  have half (k) : μ (ε k ⁻¹' {-1}) = 2⁻¹ := by
    have := h.minus k
    rw [measureReal_def] at this
    change μ {ω | ε k ω = -1} = _
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), this, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  rw [e, h.indep.measure_inter_preimage_eq_mul (range n)
    (sets := fun _ => {(-1:ℝ)}) fun _ _ => measurableSet_singleton _]
  simp [half]

omit [IsProbabilityMeasure μ] in
lemma measLate (h : Signs μ ε) (n : ℕ) : MeasurableSet {ω | WithTop.some n < win ε ω} := by
  have := ((past h.meas).le n _ (h.stops n)).compl
  convert this using 1
  ext ω
  simp

/-- The mean number of rounds is two. -/
lemma duration (h : Signs μ ε) : ∫⁻ ω, ENat.toENNReal (win ε ω) ∂μ = 2 := by
  rw [mean_eq_tsum h.measLate]
  simp_rw [h.waits]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

lemma finite (h : Signs μ ε) : ∀ᵐ ω ∂μ, win ε ω < ⊤ :=
  (finite_ae h.measLate (by rw [h.duration]; simp)).mono fun _ hw => lt_top_iff_ne_top.mpr hw

omit [IsProbabilityMeasure μ] in
/-- After `n` lost rounds the debt is `1 + 2 + ⋯ + 2^(n-1) = 2^n - 1`. -/
lemma debt (h : Signs μ ε) {n : ℕ} {ω : Ω} (hl : ∀ k < n, ε k ω ≠ 1) :
    fortune ε n ω = -(2^n - 1) := by
  have : fortune ε n ω = ∑ k ∈ range n, -(2:ℝ)^k := sum_congr rfl fun k hk => by
    rw [(h.values k ω).resolve_left (hl k (mem_range.mp hk))]; ring
  rw [this, sum_neg_distrib, geom_sum_eq (by norm_num)]
  norm_num

omit [IsProbabilityMeasure μ] in
/-- The first win pays all debts and leaves the gain one. -/
lemma gain (h : Signs μ ε) {t : ℕ} {ω : Ω} (ht : win ε ω = WithTop.some t) :
    fortune ε t ω = 1 := by
  obtain ⟨⟨h₁, h₂⟩, _⟩ := first_mem ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h₁
  have hl : WithTop.some k < win ε ω := by rw [ht]; exact WithTop.coe_lt_coe.mpr k.lt_succ_self
  have d := h.debt (lt_win.mp hl)
  have h₂ : ε k ω = 1 := h₂
  unfold fortune at d ⊢
  rw [sum_range_succ, d, h₂]
  ring

omit [IsProbabilityMeasure μ] in
/-- The two values of the stopped game at the time `n`. -/
lemma values_stopped (h : Signs μ ε) (n : ℕ) (ω : Ω) :
    (win ε ω ≤ WithTop.some n → stoppedProcess (fortune ε) (win ε) n ω = 1) ∧
    (WithTop.some n < win ε ω → stoppedProcess (fortune ε) (win ε) n ω = -(2^n - 1)) := by
  cases ht : win ε ω with
  | top =>
    refine ⟨fun e => absurd (top_le_iff.mp e) WithTop.coe_ne_top, fun e => ?_⟩
    rw [process_top ht]
    exact h.debt (lt_win.mp (by rw [ht]; exact e))
  | coe t =>
    rw [process_coe ht]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [min_eq_right (WithTop.coe_le_coe.mp e)]
      exact h.gain ht
    · rw [min_eq_left (WithTop.coe_lt_coe.mp e).le]
      exact h.debt (lt_win.mp (by rw [ht]; exact e))

/-- The part of the mean of the stopped game that comes from values above `r` tends to one. -/
lemma tails (h : Signs μ ε) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n => tailMean μ r (stoppedProcess (fortune ε) (win ε) n)) atTop (𝓝 1) := by
  have big : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have small : Tendsto (fun n : ℕ => 1 - (2⁻¹:ℝ)^n) atTop (𝓝 1) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹:ℝ)) (by norm_num)
      (by norm_num)).const_sub 1
  refine small.congr' ?_
  filter_upwards [big.eventually_gt_atTop (r+1)] with n hn
  have pos : (0:ℝ) < 2^n - 1 := by linarith
  have e : {ω | r < |stoppedProcess (fortune ε) (win ε) n ω|} = {ω | WithTop.some n < win ε ω} := by
    ext ω
    simp only [Set.mem_ofPred]
    constructor
    · intro hw
      by_contra hl
      rw [(h.values_stopped n ω).1 (not_lt.mp hl), abs_one] at hw
      linarith
    · intro hw
      rw [(h.values_stopped n ω).2 hw, abs_neg, abs_of_pos pos]
      linarith
  unfold tailMean
  rw [e, setIntegral_congr_fun (g := fun _ => (2:ℝ)^n - 1) (h.measLate n) fun ω hw => by
    simp only [(h.values_stopped n ω).2 hw, abs_neg, abs_of_pos pos],
    setIntegral_const, measureReal_def, h.waits n, ENNReal.toReal_pow, smul_eq_mul, mul_sub,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← mul_pow]
  norm_num

end Signs

/-- What the strategy does: all the assertions of the example. -/
def Doubling (h : Signs μ ε) : Prop :=
    MeasureTheory.Martingale (fortune ε) (past h.meas) μ ∧
    IsStoppingTime (past h.meas) (win ε) ∧
    (∀ n : ℕ, μ {ω | WithTop.some n < win ε ω} = 2⁻¹ ^ n) ∧
    (∀ᵐ ω ∂μ, win ε ω < ⊤) ∧ ∫⁻ ω, ENat.toENNReal (win ε ω) ∂μ = 2 ∧
    (∀ᵐ ω ∂μ, stoppedValue (fortune ε) (win ε) ω = 1) ∧
    Integrable (stoppedValue (fortune ε) (win ε)) μ ∧
    ∫ ω, stoppedValue (fortune ε) (win ε) ω ∂μ = 1 ∧ ∫ ω, fortune ε 0 ω ∂μ = 0 ∧
    (∀ n, (∀ ω, (win ε ω ≤ WithTop.some n → stoppedProcess (fortune ε) (win ε) n ω = 1) ∧
        (WithTop.some n < win ε ω → stoppedProcess (fortune ε) (win ε) n ω = -(2^n - 1))) ∧
      μ.real {ω | win ε ω ≤ WithTop.some n} = 1 - 2⁻¹ ^ n ∧
      ∫ ω, stoppedProcess (fortune ε) (win ε) n ω ∂μ = 0) ∧
    (∀ r ≥ 1, Tendsto (fun n => tailMean μ r (stoppedProcess (fortune ε) (win ε) n))
      atTop (𝓝 1)) ∧
    ¬ UI μ (stoppedProcess (fortune ε) (win ε))

theorem doubling (h : Signs μ ε) : Doubling h := by
  have one : ∀ᵐ ω ∂μ, stoppedValue (fortune ε) (win ε) ω = 1 := by
    filter_upwards [h.finite] with ω hw
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hw.ne
    rw [value_coe ht.symm]
    exact h.gain ht.symm
  have early (n : ℕ) : μ.real {ω | win ε ω ≤ WithTop.some n} = 1 - 2⁻¹ ^ n := by
    have c : {ω | win ε ω ≤ WithTop.some n} = {ω | WithTop.some n < win ε ω}ᶜ := by ext; simp
    rw [c, probReal_compl_eq_one_sub (h.measLate n), measureReal_def, h.waits n]
    simp
  refine ⟨h.martingale, h.stops, h.waits, h.finite, h.duration, one,
    (integrable_const (1:ℝ)).congr (one.mono fun _ hw => hw.symm), ?_, by simp [fortune],
    fun n => ⟨h.values_stopped n, early n, ?_⟩, fun r hr => h.tails hr, fun hu => ?_⟩
  · rw [integral_congr_ae one]; simp
  · have e : stoppedProcess (fortune ε) (win ε) n = fun ω =>
        1 - {ω | WithTop.some n < win ε ω}.indicator (fun _ => (2:ℝ)^n) ω := by
      ext ω
      by_cases hw : WithTop.some n < win ε ω
      · rw [(h.values_stopped n ω).2 hw, Set.indicator_of_mem (by exact hw)]; ring
      · rw [(h.values_stopped n ω).1 (not_lt.mp hw), Set.indicator_of_notMem (by exact hw)]; ring
    rw [e, integral_sub (integrable_const _) ((integrable_const _).indicator (h.measLate n)),
      integral_indicator (h.measLate n), setIntegral_const, measureReal_def, h.waits n]
    simp
  · obtain ⟨r, hr, hb⟩ := ((eventually_ge_atTop 1).and (hu (1/2) (by norm_num))).exists
    have := le_of_tendsto' (h.tails hr) hb
    norm_num at this

/-- The fair coin. -/
def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The sign that belongs to a throw. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Independent signs exist: throw a fair coin infinitely often. -/
lemma signs : Signs (Measure.infinitePi fun _ : ℕ => coin) fun n (ω : ℕ → Bool) => sign (ω n) := by
  have half (b : Bool) (n : ℕ) :
      (Measure.infinitePi fun _ : ℕ => coin).real {ω | ω n = b} = 1/2 := by
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => coin) n).measureReal_preimage
      (measurableSet_singleton b).nullMeasurableSet
    refine this.trans ?_
    cases b <;> simp [measureReal_def, coin]
  refine ⟨fun n => (measurable_of_countable sign).comp (measurable_pi_apply n),
    iIndepFun_infinitePi (P := fun _ => coin) (X := fun _ => sign)
      fun _ => measurable_of_countable sign, fun n ω => ?_, fun n => ?_, fun n => ?_⟩
  · cases ω n <;> simp [sign]
  · rw [← half true n]
    congr 1; ext ω
    cases h : ω n <;> norm_num [sign, h]
  · rw [← half false n]
    congr 1; ext ω
    cases h : ω n <;> norm_num [sign, h]

/-- prob.martingales.false-stopping.witness. Doubling the stake until the first win refutes the
claim that a fair game stays fair at every stopping time that is finite almost surely. -/
theorem refuted :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ε : ℕ → Ω → ℝ) (h : Signs μ ε), Doubling h) ∧
    ¬ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (F : Filtration ℕ ‹_›) (N : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ),
      MeasureTheory.Martingale N F μ → IsStoppingTime F τ → (∀ᵐ ω ∂μ, τ ω < ⊤) →
      Integrable (stoppedValue N τ) μ → ∫ ω, stoppedValue N τ ω ∂μ = ∫ ω, N 0 ω ∂μ := by
  refine ⟨⟨_, _, _, inferInstance, _, signs, doubling signs⟩, fun claim => ?_⟩
  obtain ⟨hm, hs, _, hf, _, _, hi, h₁, h₀, _⟩ := doubling signs
  have := claim _ _ _ inferInstance _ _ _ hm hs hf hi
  rw [h₁, h₀] at this
  exact one_ne_zero this

end Arche.Lessons.Martingales.FalseStopping

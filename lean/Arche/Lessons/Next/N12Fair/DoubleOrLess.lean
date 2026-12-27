import Arche.Lessons.Next.N12Fair.NoDebts
import Arche.Lessons.Next.N12Averages.Lead

/-!
# Half as much again, or half

The tosses `X 0, X 1, …` are independent, and heads (`true`) has the chance `1/2`. What is known after
`n` rounds are the first `n` tosses: the σ-algebra `past h.meas n`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Fair.DoubleOrLess
open MeasureTheory ProbabilityTheory Filter
open Arche.Lessons.Martingales.SharedDraws
open Arche.Lessons.Next.N12Averages.Lead (FairTosses)
open scoped Topology

/-- The fortune is multiplied by `3/2` for heads and by `1/2` for tails. -/
def factor (b : Bool) : ℝ := if b = true then 3 / 2 else 1 / 2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}

/-- The fortune after `n` rounds. -/
def M (X : ℕ → Ω → Bool) : ℕ → Ω → ℝ
  | 0, _ => 1
  | n + 1, ω => M X n ω * factor (X n ω)

lemma factor_ge (b : Bool) : 1 / 2 ≤ factor b := by unfold factor; split <;> norm_num

lemma factor_le (b : Bool) : factor b ≤ 3 / 2 := by unfold factor; split <;> norm_num

omit mΩ in
/-- `M_n ≥ 2^{-n}`. -/
lemma M_ge (n : ℕ) (ω : Ω) : (1 / 2 : ℝ) ^ n ≤ M X n ω := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [pow_succ, M]
    exact mul_le_mul ih (factor_ge _) (by norm_num) ((by positivity : (0 : ℝ) ≤ _).trans ih)

omit mΩ in
lemma M_pos (n : ℕ) (ω : Ω) : 0 < M X n ω := lt_of_lt_of_le (by positivity) (M_ge n ω)

omit mΩ in
lemma M_le (n : ℕ) (ω : Ω) : M X n ω ≤ (3 / 2) ^ n := by
  induction n with
  | zero => simp [M]
  | succ n ih =>
    rw [pow_succ, M]
    exact mul_le_mul ih (factor_le _) (le_trans (by norm_num) (factor_ge _)) (by positivity)

lemma M_known (h : FairTosses μ X) (n : ℕ) : Measurable[past h.meas n] (M X n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.mono ((past h.meas).mono n.le_succ) le_rfl).mul
      ((measurable_of_finite factor).comp (past_measurable h.meas n.lt_succ_self))

variable [IsProbabilityMeasure μ]

lemma M_int (h : FairTosses μ X) (n : ℕ) : Integrable (M X n) μ :=
  Integrable.of_bound ((M_known h n).mono ((past h.meas).le n) le_rfl).aestronglyMeasurable
    ((3 / 2) ^ n) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (M_pos n ω).le]; exact M_le n ω)

lemma factor_int (h : FairTosses μ X) (n : ℕ) : Integrable (fun ω => factor (X n ω)) μ :=
  Integrable.of_bound ((measurable_of_finite factor).comp (h.meas n)).aestronglyMeasurable (3 / 2)
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (le_trans (by norm_num) (factor_ge _))]; exact factor_le _)

/-- The mean factor is `1/2 · 3/2 + 1/2 · 1/2 = 1`. -/
lemma factor_mean (h : FairTosses μ X) (n : ℕ) : ∫ ω, factor (X n ω) ∂μ = 1 := by
  have m : MeasurableSet {ω | X n ω = true} := h.meas n (measurableSet_singleton true)
  have e : (fun ω => factor (X n ω)) =
      fun ω => 1 / 2 + {ω | X n ω = true}.indicator (1 : Ω → ℝ) ω := by
    ext ω
    by_cases t : X n ω = true <;> simp [factor, t, Set.indicator]; norm_num
  rw [e, integral_add (g := {ω | X n ω = true}.indicator (1 : Ω → ℝ)) (integrable_const _)
      ((integrable_const (1 : ℝ)).indicator m),
    integral_indicator_one m, h.heads]
  norm_num

/-- Step 1, part (a). Given the first `n` tosses, the mean of `M_{n+1}` is `M_n`. -/
lemma fair (h : FairTosses μ X) : Martingale (M X) (past h.meas) μ := by
  refine martingale_nat (fun n => (M_known h n).stronglyMeasurable) (M_int h) fun n => ?_
  have pull := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := past h.meas n)
    (f := M X n) (g := fun ω => factor (X n ω)) (M_known h n).stronglyMeasurable
    (M_int h (n + 1)) (factor_int h n)
  have draw := next_mean h.meas h.indep n (measurable_of_finite factor)
  filter_upwards [pull, draw] with ω p d
  refine Eq.symm (p.trans ?_)
  rw [Pi.mul_apply, d, factor_mean h n, mul_one]

lemma mean (h : FairTosses μ X) (n : ℕ) : ∫ ω, M X n ω ∂μ = 1 := by
  have := (fair h).setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at this
  rw [← this]
  simp [M]

/-- Step 2, part (b). Near a positive limit the quotient of two successive values would tend to `1`,
but it is always `3/2` or `1/2`. -/
lemma to_zero (h : FairTosses μ X) : ∀ᵐ ω ∂μ, Tendsto (fun n => M X n ω) atTop (𝓝 0) := by
  obtain ⟨Y, -, -, lim, -⟩ := (NoDebts.no_debts (fair h) fun n ω => (M_pos n ω).le).2.1
  filter_upwards [lim] with ω hω
  have zero : Y ω = 0 := by
    by_contra ne
    have quot : Tendsto (fun n => M X (n + 1) ω / M X n ω) atTop (𝓝 1) := by
      have := ((tendsto_add_atTop_iff_nat 1).mpr hω).div hω ne
      rwa [div_self ne] at this
    have eq (n : ℕ) : M X (n + 1) ω / M X n ω = factor (X n ω) := by
      rw [M, mul_div_cancel_left₀ _ (M_pos n ω).ne']
    obtain ⟨n, hn⟩ := (quot.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))).exists
    rw [eq, Real.dist_eq, abs_lt] at hn
    unfold factor at hn
    split at hn <;> linarith [hn.1, hn.2]
  rwa [zero] at hω

/-- `x.prob.martingales.double-or-less.solution`. The game begins with `1` and is multiplied by `3/2`
for heads and by `1/2` for tails.
(a) It is a martingale for the first `n` tosses, and all means are `1`.
(b) Almost surely it tends to `0`.
(c) Whatever random variable `Y` one takes as the limit, its mean, given the first `n` tosses, is
almost surely `0`, while `M_n ≥ 2^{-n} > 0`; so for no `n` is `M_n` this mean. -/
theorem double_or_less (h : FairTosses μ X) :
    ((∀ ω, M X 0 ω = 1 ∧ ∀ n, M X (n + 1) ω = M X n ω * if X n ω = true then 3 / 2 else 1 / 2) ∧
      Martingale (M X) (past h.meas) μ ∧ ∀ n, ∫ ω, M X n ω ∂μ = 1) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => M X n ω) atTop (𝓝 0)) ∧
    ∀ Y : Ω → ℝ, (∀ᵐ ω ∂μ, Tendsto (fun n => M X n ω) atTop (𝓝 (Y ω))) → ∀ n,
      μ[Y | past h.meas n] =ᵐ[μ] 0 ∧ (∀ ω, 0 < (1 / 2 : ℝ) ^ n ∧ (1 / 2) ^ n ≤ M X n ω) ∧
        ¬ M X n =ᵐ[μ] μ[Y | past h.meas n] := by
  refine ⟨⟨fun ω => ⟨rfl, fun n => rfl⟩, fair h, mean h⟩, to_zero h, fun Y hY n => ?_⟩
  have zero : Y =ᵐ[μ] 0 := by
    filter_upwards [hY, to_zero h] with ω a b using tendsto_nhds_unique a b
  have given : μ[Y | past h.meas n] =ᵐ[μ] 0 := by
    refine (condExp_congr_ae zero).trans ?_
    rw [condExp_zero]
  refine ⟨given, fun ω => ⟨by positivity, M_ge n ω⟩, fun e => ?_⟩
  obtain ⟨ω, hω⟩ := (e.trans given).exists
  exact (M_pos n ω).ne' hω

end Arche.Lessons.Next.N12Fair.DoubleOrLess

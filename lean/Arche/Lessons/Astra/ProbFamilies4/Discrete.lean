import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ProbFamilies4.Discrete

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Nat

noncomputable section

def toss (x : Bool) : ℝ := if x then 1 else 0
def oddsLog (p : ℝ) := log (p / (1 - p))
def coinA (η : ℝ) := log (1 + exp η)
def weights : Measure ℕ :=
  Measure.sum (fun n => ENNReal.ofReal (1 / (n.factorial : ℝ)) • Measure.dirac n)

/-- H is all of ℝ, with the indicated log partition function. -/
def Full {X : Type} [MeasurableSpace X] (μ : Measure X) (T : X → ℝ) (A : ℝ → ℝ) : Prop :=
  SigmaFinite μ ∧ 0 < μ univ ∧ Measurable T ∧
  ∀ η, Integrable (fun x => exp (η * T x)) μ ∧
    (∫ x, exp (η * T x) ∂μ) = exp (A η) ∧ log (∫ x, exp (η * T x) ∂μ) = A η

def Coin : Prop :=
  Full Measure.count toss coinA ∧
  (∀ η, ∃ p ∈ Ioo (0 : ℝ) 1, oddsLog p = η) ∧
  ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
    bernoulliMeasure true false p = Measure.count.withDensity
      (fun x => ENNReal.ofReal (exp (oddsLog p * toss x - coinA (oddsLog p))))

def Poisson : Prop :=
  (∀ n, weights {n} = ENNReal.ofReal (1 / (n.factorial : ℝ))) ∧
  Full weights Nat.cast exp ∧
  (∀ η, ∃ r : ℝ≥0, 0 < r ∧ log r = η) ∧
  ∀ r : ℝ≥0, 0 < r →
    poissonMeasure r = weights.withDensity
      (fun n => ENNReal.ofReal (exp (log r * n - exp (log r)))) ∧
    (∫ n, (n : ℝ) ∂poissonMeasure r) = r

private lemma all {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → ℝ} {a η : ℝ}
    (h : (∫ x, exp (η * T x) ∂μ) = exp a) :
    Integrable (fun x => exp (η * T x)) μ ∧
    (∫ x, exp (η * T x) ∂μ) = exp a ∧ log (∫ x, exp (η * T x) ∂μ) = a := by
  refine ⟨?_, h, by rw [h, log_exp]⟩
  by_contra hn
  exact (exp_pos a).ne' (h.symm.trans (integral_undef hn))

theorem coin : Coin := by
  refine ⟨⟨inferInstance, by exact lt_of_lt_of_le (by simp) (measure_mono (subset_univ ({true} : Set Bool))), measurable_of_finite _, fun η => all ?_⟩, ?_, ?_⟩
  · rw [integral_count, Fintype.sum_bool, coinA, exp_log (by positivity)]
    simp [toss, add_comm]
  · intro η
    refine ⟨exp η / (1 + exp η), ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
    rw [oddsLog, show exp η / (1 + exp η) / (1 - exp η / (1 + exp η)) = exp η by
      field_simp; ring, log_exp]
  intro p hp hq
  have h : 0 < 1 - (p : ℝ) := sub_pos.mpr hq
  apply Measure.ext_of_singleton
  intro x
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton, Measure.count_singleton,
    mul_one, ← ofReal_measureReal (μ := bernoulliMeasure true false p) (s := {x})]
  congr 1
  rw [exp_sub,coinA,exp_log (by positivity)]
  have he : exp (oddsLog p) = (p : ℝ) / (1 - (p : ℝ)) := exp_log (div_pos hp h)
  cases x <;> simp [toss,he] <;> field_simp <;> ring

private lemma mass (n : ℕ) : weights {n} = ENNReal.ofReal (1 / (n.factorial : ℝ)) :=
  by rw [weights, Measure.sum_smul_dirac_singleton]

private lemma partition (η : ℝ) :
    (∫ n, exp (η * (n : ℝ)) ∂weights) = exp (exp η) := by
  rw [weights, integral_sum_dirac (by simp)]
  convert (NormedSpace.expSeries_div_hasSum_exp (exp η)).tsum_eq using 1
  · congr 1
    funext n
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm η, Real.exp_natCast_mul]
    ring
  · exact congrFun Real.exp_eq_exp_ℝ _

private lemma mean (r : ℝ≥0) : (∫ n, (n : ℝ) ∂poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero, smul_eq_mul]
  convert (hasSum_one_poissonMeasure r).mul_left (r : ℝ) using 1
  · funext n
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  · rw [mul_one]

theorem poisson : Poisson := by
  have hi : Integrable (fun _ : ℕ => (1 : ℝ)) weights := by
    simpa using (all (T := Nat.cast) (partition 0)).1
  have : IsFiniteMeasure weights := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi
  refine ⟨mass, ⟨inferInstance, ?_, .of_discrete, fun η => all (partition η)⟩, ?_, ?_⟩
  · apply lt_of_lt_of_le _ (measure_mono (subset_univ ({0} : Set ℕ)))
    simp [mass]
  · intro η
    exact ⟨⟨exp η,(exp_pos _).le⟩,exp_pos _,log_exp _⟩
  intro r hr
  refine ⟨?_, mean r⟩
  apply Measure.ext_of_singleton
  intro n
  have h : 0 < (r : ℝ) := hr
  rw [poissonMeasure_singleton, withDensity_apply _ (measurableSet_singleton n), lintegral_singleton,
    mass, ← ENNReal.ofReal_mul (exp_pos _).le, exp_log h, sub_eq_add_neg, exp_add,
    mul_comm (log _), Real.exp_natCast_mul, exp_log h]
  ring_nf

theorem discrete : Coin ∧ Poisson := ⟨coin, poisson⟩

end
end Arche.Lessons.Astra.ProbFamilies4.Discrete

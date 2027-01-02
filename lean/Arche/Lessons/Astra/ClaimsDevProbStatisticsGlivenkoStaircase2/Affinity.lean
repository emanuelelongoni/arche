import Arche.Lessons.Statistics.Maximum
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Affinity

open MeasureTheory ProbabilityTheory Set
open Arche.Lessons.Statistics.SharedB Arche.Lessons.Statistics.Maximum

noncomputable section

def coin (p : unitInterval) (b : Bool) := (bernoulliMeasure true false p).real {b}

def uniform (a b : ℝ) : ℝ → ℝ := (Icc a b).indicator fun _ => (b - a)⁻¹

theorem uniform_density {a b : ℝ} (h : a < b) :
    Density volume (cond (volume : Measure ℝ) (Icc a b)) (uniform a b) := by
  refine ⟨measurable_const.indicator measurableSet_Icc,
    indicator_nonneg (fun _ _ => inv_nonneg.mpr (sub_nonneg.mpr h.le)), ?_⟩
  intro s _
  have e : (fun x => ENNReal.ofReal (uniform a b x)) =
      (Icc a b).indicator (fun _ => ENNReal.ofReal (b - a)⁻¹) := by
    funext x
    by_cases hx : x ∈ Icc a b <;> simp [uniform, hx]
  rw [cond_apply measurableSet_Icc, e, setLIntegral_indicator measurableSet_Icc,
    setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_inv_of_pos (sub_pos.mpr h)]

def fifth : unitInterval := ⟨1/5, by constructor <;> norm_num⟩
def fourFifths : unitInterval := ⟨4/5, by constructor <;> norm_num⟩

theorem affinity_of_two_laws :
    affinity Measure.count (coin fifth) (coin fourFifths) = 4/5 ∧
    affinity volume (uniform 0 1) (uniform 0 4) = 1/2 ∧
    affinity volume (uniform 0 1) (uniform 2 3) = 0 ∧
    (∀ x, Real.sqrt (uniform 0 1 x * uniform 0 4 x) =
      (Icc (0 : ℝ) 1).indicator (fun _ => (1/2 : ℝ)) x) ∧
    (∀ x, uniform 0 1 x * uniform 2 3 x = 0) := by
  have common (x : ℝ) : Real.sqrt (uniform 0 1 x * uniform 0 4 x) =
      (Icc (0 : ℝ) 1).indicator (fun _ => (1/2 : ℝ)) x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have h4 : x ∈ Icc (0 : ℝ) 4 := ⟨hx.1, hx.2.trans (by norm_num)⟩
      simp only [uniform, indicator_of_mem hx, indicator_of_mem h4]
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
      norm_num
    · simp [uniform,hx]
  have apart (x : ℝ) : uniform 0 1 x * uniform 2 3 x = 0 := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have h2 : x ∉ Icc (2 : ℝ) 3 := fun h => by linarith [hx.2, h.1]
      simp [uniform,h2]
    · simp [uniform,hx]
  refine ⟨?_, ?_, ?_, common, apart⟩
  · have hs : Real.sqrt (4 / 25) = 2/5 := by
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
      norm_num
    have h (b : Bool) : coin fifth b * coin fourFifths b = 4/25 := by
      cases b <;> norm_num [coin, fifth, fourFifths]
    rw [affinity, integral_count, Fintype.sum_bool, h, h, hs]
    norm_num
  · unfold affinity
    simp_rw [common]
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    norm_num [Real.volume_real_Icc]
  · simp [affinity, apart]

def bound {S : Type*} [MeasurableSpace S] (μ : Measure S) (p : Fin 3 → S → ℝ) :=
  ∑ θ ∈ Finset.univ.erase (0 : Fin 3), affinity μ (p 0) (p θ) ^ 3

/-- Law 1 is indexed by 0. The comparison is among bounds supplied by the
duel sum, not a lower bound on the actual error. -/
theorem wrong_winner {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [SigmaFinite μ]
    {L : Fin 3 → Measure S} [∀ θ, IsProbabilityMeasure (L θ)] {p : Fin 3 → S → ℝ}
    {X : ℕ → Ω → S} (hp : ∀ i, Density μ (L i) (p i)) (hx : Sample P (L 0) X)
    (h1 : affinity μ (p 0) (p 1) = 1/2) (h2 : affinity μ (p 0) (p 2) = 1/4) :
    P.real {ω | mle p X 3 ω ≠ 0} ≤ 9/64 ∧
    bound μ p = 9/64 ∧
    IsLeast {x : ℝ | x ∈ ({1/8,9/64,27/64,3/4} : Set ℝ) ∧ bound μ p ≤ x} (9/64) ∧
    1/8 < bound μ p ∧ bound μ p < 27/64 ∧ bound μ p < 3/4 := by
  have e : bound μ p = 9/64 := by
    rw [bound, show Finset.univ.erase (0 : Fin 3) = {1,2} by decide]
    norm_num [h1,h2]
  refine ⟨(error hp hx 3).trans_eq e, e, ⟨?_,fun _ h => e ▸ h.2⟩, ?_⟩
  all_goals norm_num [e]

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase2.Affinity

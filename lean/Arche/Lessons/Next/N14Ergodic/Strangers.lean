import Arche.Lessons.Ergodic.Birkhoff
import Arche.Lessons.Next.N14Ergodic.Stretching

/-! Two different ergodic weights of one map live on disjoint invariant sets. -/

open MeasureTheory Filter Set Function
open scoped Topology

namespace Arche.Lessons.Next.N14Ergodic.Strangers

open Arche.Lessons.Ergodic.Birkhoff Stretching

variable {X : Type*} [MeasurableSpace X] {T : X → X}

/-- The share of the times `i < n` at which the orbit of `x` is in `A`. -/
noncomputable def share (T : X → X) (A : Set X) (n : ℕ) (x : X) : ℝ :=
  mean T (A.indicator fun _ => 1) x n

open Classical in
omit [MeasurableSpace X] in
/-- The share is the number of the visits divided by `n`. -/
lemma share_eq (A : Set X) (n : ℕ) (x : X) :
    share T A n x = (((Finset.range n).filter fun i => T^[i] x ∈ A).card : ℝ) / n := by
  simp only [share, mean, birkhoffSum, indicator_apply, Finset.sum_boole]

/-- The points for which the share of the visits to `A` tends to `l`. -/
def shareSet (T : X → X) (A : Set X) (l : ℝ) : Set X :=
  {x | Tendsto (fun n => share T A n x) atTop (𝓝 l)}

lemma measurable_share (hT : Measurable T) {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (share T A n) := by
  have hf : Measurable (A.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hA
  unfold share mean birkhoffSum
  exact (Finset.measurable_sum _ fun i _ => hf.comp (hT.iterate i)).div_const _

lemma measurableSet_shareSet (hT : Measurable T) {A : Set X} (hA : MeasurableSet A) (l : ℝ) :
    MeasurableSet (shareSet T A l) :=
  measurableSet_tendsto (𝓝 l) (measurable_share hT hA)

omit [MeasurableSpace X] in
/-- The shares for `x` and for `T x` differ by at most `1/n`. -/
lemma share_diff (A : Set X) (n : ℕ) (x : X) : |share T A n (T x) - share T A n x| ≤ 1 / n := by
  rw [share, share, mean, mean, ← sub_div, birkhoffSum_apply_sub_birkhoffSum, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
  by_cases h1 : T^[n] x ∈ A <;> by_cases h2 : x ∈ A <;> simp [h1, h2]

omit [MeasurableSpace X] in
lemma shareSet_invariant (A : Set X) (l : ℝ) : T ⁻¹' shareSet T A l = shareSet T A l := by
  ext x
  have h : Tendsto (fun n => share T A n (T x) - share T A n x) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => share_diff A n x) tendsto_one_div_atTop_nhds_zero_nat
  constructor
  · intro hx
    have := Tendsto.sub hx h
    simp only [sub_sub_cancel, sub_zero] at this
    exact this
  · intro hx
    have := Tendsto.add hx h
    simp only [add_sub_cancel, add_zero] at this
    exact this

/-- Birkhoff's theorem for an ergodic weight: almost every orbit is in `A` for the share `ν(A)` of
the time. -/
lemma share_tendsto {ν : Measure X} [IsProbabilityMeasure ν] (ht : MeasurePreserving T ν ν)
    (he : ZeroOne T ν) {A : Set X} (hA : MeasurableSet A) : ∀ᵐ x ∂ν, x ∈ shareSet T A (ν.real A) := by
  obtain ⟨g, conv, -, -, -, -, hg⟩ :=
    birkhoff ht ((integrable_const (1 : ℝ)).indicator hA : Integrable (A.indicator fun _ => (1 : ℝ)) ν)
  filter_upwards [conv, hg he] with x h1 h2
  rw [h2, integral_indicator_const _ hA, smul_eq_mul, mul_one] at h1
  exact h1

/-- `ana.orbit-means.strangers.proof`. If the measurable map `T` preserves two different probability
measures `μ` and `ν` and is ergodic for both, then an invariant measurable set `E` has `μ(E) = 1` and
`ν(E) = 0`. -/
theorem strangers {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hne : μ ≠ ν)
    (hT : Measurable T) (hμ : MeasurePreserving T μ μ) (hν : MeasurePreserving T ν ν)
    (eμ : ZeroOne T μ) (eν : ZeroOne T ν) :
    ∃ E : Set X, MeasurableSet E ∧ T ⁻¹' E = E ∧ μ E = 1 ∧ ν E = 0 := by
  obtain ⟨A, hA, hd⟩ : ∃ A, MeasurableSet A ∧ μ.real A ≠ ν.real A := by
    by_contra! h
    exact hne (Measure.ext fun A hA =>
      (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 (h A hA))
  have hE := measurableSet_shareSet hT hA (μ.real A)
  refine ⟨shareSet T A (μ.real A), hE, shareSet_invariant A _,
    (mem_ae_iff_prob_eq_one hE).1 (share_tendsto hμ eμ hA), ?_⟩
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [share_tendsto hν eν hA] with x hx h
  exact hd (tendsto_nhds_unique h hx)

end Arche.Lessons.Next.N14Ergodic.Strangers

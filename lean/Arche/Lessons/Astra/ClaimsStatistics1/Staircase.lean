import Arche.Lessons.Statistics.Uniform
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Moments.Variance

noncomputable section
namespace Arche.Lessons.Astra.ClaimsStatistics1.Staircase

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical
open Arche.Lessons.Statistics.Uniform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : Measure ℝ} [IsProbabilityMeasure L] {n K : ℕ}

def share (X : Fin n → Ω → ℝ) (ω : Ω) (A : Set ℝ) : ℝ :=
  ((Finset.univ.filter fun i => X i ω ∈ A).card : ℝ) / n

/-- Distribution of one sample entry selected uniformly. -/
def sample (X : Fin n → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  (uniformOn (univ : Set (Fin n))).map (fun i => X i ω)

omit [MeasurableSpace Ω] in
lemma sample_prob [NeZero n] (X : Fin n → Ω → ℝ) (ω : Ω) :
    IsProbabilityMeasure (sample X ω) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

omit [MeasurableSpace Ω] in
lemma sample_share (X : Fin n → Ω → ℝ) (ω : Ω) {A : Set ℝ} (hA : MeasurableSet A) :
    (sample X ω).real A = share X ω A := by
  rw [sample, map_measureReal_apply Measurable.of_discrete hA, measureReal_def, uniformOn_univ,
    share, ENNReal.toReal_div, Fintype.card_fin, Measure.count_apply_finite _ (toFinite _),
    ENNReal.toReal_natCast]
  congr 2
  ext i
  simp

/-- A Bernoulli test at any one measurable set, including open and closed half-lines. -/
lemma single (hn : 0 < n) (hk : 2 ≤ K) {X : Fin n → Ω → ℝ}
    (m : ∀ i, Measurable (X i)) (ind : iIndepFun X P) (law : ∀ i, P.map (X i) = L)
    {A : Set ℝ} (hA : MeasurableSet A) :
    P.real {ω | 1 / (K : ℝ) ≤ |share X ω A - L.real A|} ≤ (K : ℝ)^2 / (4*n) := by
  let f : ℝ → ℝ := A.indicator (fun _ => 1)
  let Y : Fin n → Ω → ℝ := fun i => f ∘ X i
  have mf : Measurable f := measurable_const.indicator hA
  have my (i) : Measurable (Y i) := mf.comp (m i)
  have by' (i) : ∀ᵐ ω ∂P, Y i ω ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun ω => by
      by_cases h : X i ω ∈ A <;> simp [Y, f, h]
  have lp (i) : MemLp (Y i) 2 P := memLp_of_bounded (by' i) (my i).aestronglyMeasurable 2
  have yi (i) : ∫ ω, Y i ω ∂P = L.real A := by
    change (∫ ω, f (X i ω) ∂P) = _
    rw [← integral_map (f := f) (m i).aemeasurable mf.aestronglyMeasurable, law i,
      integral_indicator_const _ hA, smul_eq_mul, mul_one]
  let S := ∑ i, Y i
  have lpS : MemLp S 2 P := memLp_finsetSum _ (fun i _ => lp i)
  have mean : ∫ ω, S ω ∂P = n * L.real A := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (lp i).integrable (by norm_num))]
    simp [yi]
  have hv : variance S P ≤ (n : ℝ) / 4 := by
    have hi : iIndepFun Y P := ind.comp (fun _ => f) (fun _ => mf)
    rw [show S = ∑ i, Y i from rfl, IndepFun.variance_sum (fun i _ => lp i)
      (fun i _ j _ h => hi.indepFun h)]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      variance_le_sq_of_bounded (by' i) (my i).aemeasurable)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hn' : 0 < (n : ℝ) := by positivity
  have hk' : 0 < (K : ℝ) := by positivity
  have cheb := meas_ge_le_variance_div_sq lpS (show 0 < (n : ℝ) / K by positivity)
  have eq : {ω | 1 / (K : ℝ) ≤ |share X ω A - L.real A|} =
      {ω | (n : ℝ) / K ≤ |S ω - ∫ v, S v ∂P|} := by
    ext ω
    have hs : share X ω A = S ω / n := by
      simp [share, S, Y, f, Finset.sum_apply, Set.indicator_apply]
    simp only [mem_setOf, hs, mean]
    rw [show S ω / n - L.real A = (S ω - n * L.real A) / n by field_simp,
      abs_div, abs_of_pos hn', le_div_iff₀ hn', one_div, mul_comm, ← div_eq_mul_inv]
  rw [eq, measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine cheb.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
  field_simp


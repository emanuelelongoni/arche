import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Definitions of `prob.statistics.model` and `prob.statistics.sufficient`, shared by the
certificates of this folder. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Arche.Lessons.Statistics.Defs

variable {X Y Θ : Type*} [MeasurableSpace X]

/-- The law `P` has the density `p ≥ 0` (a finite measurable function) for `μ`. -/
structure HasDensity (μ P : Measure X) (p : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  measurable : Measurable p
  law : ∀ A, MeasurableSet A → P A = ∫⁻ x in A, ENNReal.ofReal (p x) ∂μ

namespace HasDensity
variable {μ P : Measure X} {p : X → ℝ}

lemma eq_withDensity (h : HasDensity μ P p) : P = μ.withDensity (fun x => ENNReal.ofReal (p x)) := by
  ext A hA
  rw [h.law A hA, withDensity_apply _ hA]

lemma integrable_iff (h : HasDensity μ P p) {f : X → ℝ} :
    Integrable f P ↔ Integrable (fun x => f x * p x) μ := by
  rw [h.eq_withDensity, integrable_withDensity_iff h.measurable.ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal (h.nonneg _)]

lemma integral_eq (h : HasDensity μ P p) (f : X → ℝ) : ∫ x, f x ∂P = ∫ x, f x * p x ∂μ := by
  rw [h.eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal (h.nonneg _), mul_comm]

lemma lintegral_eq (h : HasDensity μ P p) {f : X → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f x ∂P = ∫⁻ x, ENNReal.ofReal (p x) * f x ∂μ := by
  rw [h.eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ h.measurable.ennreal_ofReal hf]
  rfl

lemma ae_pos (h : HasDensity μ P p) : ∀ᵐ x ∂P, 0 < p x := by
  have hs : MeasurableSet {x | p x ≤ 0} := measurableSet_le h.measurable measurable_const
  rw [ae_iff]
  simp only [not_lt]
  rw [h.law _ hs, setLIntegral_congr_fun hs (g := fun _ => 0)
    (fun x hx => ENNReal.ofReal_of_nonpos hx)]
  simp

lemma integrable [IsProbabilityMeasure P] (h : HasDensity μ P p) : Integrable p μ := by
  simpa using h.integrable_iff.1 (integrable_const (1 : ℝ))

lemma integral_one [IsProbabilityMeasure P] (h : HasDensity μ P p) : ∫ x, p x ∂μ = 1 := by
  simpa using (h.integral_eq (fun _ => 1)).symm

/-- The list of `n` independent observations has the product density (prob.statistics.model,
by Fubini on boxes). -/
lemma pi [SigmaFinite μ] [IsProbabilityMeasure P] (h : HasDensity μ P p) (n : ℕ) :
    HasDensity (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => P)
      (fun x => ∏ i, p (x i)) := by
  have hm : Measurable (fun x : Fin n → X => ∏ i, p (x i)) :=
    Finset.measurable_fun_prod _ fun i _ => h.measurable.comp (measurable_pi_apply i)
  refine ⟨fun x => Finset.prod_nonneg fun i _ => h.nonneg _, hm, ?_⟩
  suffices e : (Measure.pi fun _ : Fin n => P) = (Measure.pi fun _ : Fin n => μ).withDensity
      (fun x => ENNReal.ofReal (∏ i, p (x i))) by
    intro A hA
    rw [e, withDensity_apply _ hA]
  refine Measure.pi_eq fun s hs => ?_
  have box : ∀ x : Fin n → X, (univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, p (x i))) x =
      ENNReal.ofReal (∏ i, (s i).indicator p (x i)) := by
    intro x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ i)) p).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [mem_univ_pi] using hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi p), ENNReal.ofReal_zero]
  have ig (i : Fin n) : Integrable ((s i).indicator p) μ := h.integrable.indicator (hs i)
  have pos (i : Fin n) (x : X) : 0 ≤ (s i).indicator p x := indicator_nonneg (fun x _ => h.nonneg x) x
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
    lintegral_congr box, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod ig)
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => pos i _),
    integral_fintype_prod_eq_prod (fun i => (s i).indicator p),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg (pos i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (ig i) (Filter.Eventually.of_forall (pos i)),
    h.law _ (hs i), ← lintegral_indicator (hs i)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s i <;> simp [hx]

end HasDensity

/-- One toss of a coin with the chance `t` for heads (`true`). -/
def coinMass (t : ℝ) (b : Bool) : ℝ := if b then t else 1 - t

def coin (t : ℝ) : Measure Bool := Measure.count.withDensity fun b => ENNReal.ofReal (coinMass t b)

lemma coinMass_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (b : Bool) : 0 ≤ coinMass t b := by
  cases b
  · simpa [coinMass] using ht.2
  · simpa [coinMass] using ht.1

lemma coin_density {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : HasDensity .count (coin t) (coinMass t) :=
  ⟨coinMass_nonneg ht, .of_discrete, fun _ hA => withDensity_apply _ hA⟩

lemma coin_prob {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (coin t) := by
  constructor
  rw [coin, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_count, tsum_fintype,
    Fintype.sum_bool, ← ENNReal.ofReal_add (coinMass_nonneg ht _) (coinMass_nonneg ht _)]
  simp [coinMass]

/-- The number of heads. -/
def heads {n : ℕ} (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

lemma heads_le {n : ℕ} (x : Fin n → Bool) : heads x ≤ n := by
  simpa [heads] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i = true)

/-- A sequence with `k` heads has the probability `t^k (1-t)^(n-k)`. -/
lemma prod_coinMass (t : ℝ) {n : ℕ} (x : Fin n → Bool) :
    ∏ i, coinMass t (x i) = t ^ heads x * (1 - t) ^ (n - heads x) := by
  unfold coinMass
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => x i = true)
  rw [Finset.card_univ, Fintype.card_fin] at this
  unfold heads
  omega

/-- The law of `n` independent tosses. -/
abbrev tosses (n : ℕ) (t : ℝ) : Measure (Fin n → Bool) := Measure.pi fun _ => coin t

/-- An expectation over `n` tosses is a sum over the `2^n` sequences. -/
lemma integral_tosses {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ∫ x, f x ∂tosses n t = ∑ x, f x * (t ^ heads x * (1 - t) ^ (n - heads x)) := by
  have := coin_prob ht
  rw [((coin_density ht).pi n).integral_eq, integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : (Measure.pi fun _ : Fin n => (Measure.count : Measure Bool)).real {x} = 1 := by
    rw [Measure.real, Measure.pi_singleton]; simp
  rw [this, one_smul, prod_coinMass]

lemma tosses_singleton {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {n : ℕ} (x : Fin n → Bool) :
    (tosses n t).real {x} = t ^ heads x * (1 - t) ^ (n - heads x) := by
  rw [← integral_indicator_one (measurableSet_singleton x), integral_tosses ht]
  simp [indicator_apply]

/-- A test: a measurable function with values in `[0,1]`. -/
structure IsTest (φ : X → ℝ) : Prop where
  measurable : Measurable φ
  nonneg : ∀ x, 0 ≤ φ x
  le_one : ∀ x, φ x ≤ 1

lemma IsTest.integrable {P : Measure X} [IsProbabilityMeasure P] {φ : X → ℝ} (h : IsTest φ) :
    Integrable φ P :=
  Integrable.of_bound h.measurable.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg x)]; exact h.le_one x)

/-- A likelihood ratio test with the number `k`. -/
structure IsRatioTest (p₀ p₁ : X → ℝ) (k : ℝ) (φ : X → ℝ) : Prop extends IsTest φ where
  k_nonneg : 0 ≤ k
  one : ∀ x, k * p₀ x < p₁ x → φ x = 1
  zero : ∀ x, p₁ x < k * p₀ x → φ x = 0

/-- `S` is an unbiased estimator of `g`. -/
structure IsUnbiased (P : Θ → Measure X) (g : Θ → ℝ) (S : X → ℝ) : Prop where
  measurable : Measurable S
  integrable : ∀ θ, Integrable S (P θ)
  mean : ∀ θ, ∫ x, S x ∂P θ = g θ

/-- `κ` is a kernel that shows that `T` is sufficient: on each fibre of `T` its sum is `1`, and
`P_θ(X=x) = P_θ(T(X)=T(x)) κ(x)`. -/
structure IsKernel (P : Θ → Measure X) (T : X → Y) (κ : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ κ x
  le_one : ∀ x, κ x ≤ 1
  sum : ∀ t ∈ range T, HasSum (fun x : T ⁻¹' {t} => κ x) 1
  law : ∀ θ x, (P θ).real {x} = (P θ).real (T ⁻¹' {T x}) * κ x

/-- `T` is sufficient for the model `P`. -/
def Sufficient (P : Θ → Measure X) (T : X → Y) : Prop := ∃ κ : X → ℝ, IsKernel P T κ

end Arche.Lessons.Statistics.Defs

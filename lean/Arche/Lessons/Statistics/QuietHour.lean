import Arche.Lessons.Statistics.Sufficient
import Arche.Lessons.Statistics.RaoBlackwell
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Data.Nat.Choose.Multinomial

open MeasureTheory ProbabilityTheory Set Finset
open scoped Nat NNReal
open Arche.Lessons.Statistics.Defs Arche.Lessons.Statistics.Sufficient
open Arche.Lessons.Statistics.RaoBlackwell
noncomputable section
namespace Arche.Lessons.Statistics.QuietHour

/-- The law of the numbers of calls in `n` hours. -/
abbrev calls (n : ℕ) (l : {r : ℝ≥0 // 0 < r}) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ => poissonMeasure l.1

/-- The total number of calls. -/
def total {n : ℕ} (x : Fin n → ℕ) : ℕ := ∑ i, x i

/-- The factor `h(x) = 1/(x₁! ⋯ xₙ!)`. -/
def h {n : ℕ} (x : Fin n → ℕ) : ℝ := 1 / ∏ i, ((x i)! : ℝ)

/-- The kernel `t!/(n^t x₁! ⋯ xₙ!)`. -/
def κ {n : ℕ} (x : Fin n → ℕ) : ℝ := (total x)! / ((n : ℝ) ^ total x * ∏ i, ((x i)! : ℝ))

lemma h_nonneg {n : ℕ} (x : Fin n → ℕ) : 0 ≤ h x := by unfold h; positivity

/-- The probability of a list. -/
lemma mass {n : ℕ} (l : {r : ℝ≥0 // 0 < r}) (x : Fin n → ℕ) :
    (calls n l).real {x} = Real.exp (-(n * (l.1 : ℝ))) * (l.1 : ℝ) ^ total x * h x := by
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  have e (i : Fin n) : (poissonMeasure l.1 {x i}).toReal =
      Real.exp (-l.1) * (l.1 : ℝ) ^ x i / (x i)! := poissonMeasure_real_singleton _ _
  simp_rw [e]
  rw [prod_div_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_pow_eq_pow_sum, ← Real.exp_natCast_mul, h, total]
  ring_nf

/-- The multinomial theorem with weights. -/
lemma multinomial {n : ℕ} (a : Fin n → ℝ) (t : ℕ) :
    ∑ x ∈ piAntidiag univ t, h x * ∏ i, a i ^ x i = (∑ i, a i) ^ t / t ! := by
  rw [sum_pow_eq_sum_piAntidiag, sum_div]
  refine sum_congr rfl fun x hx => ?_
  have s := Nat.multinomial_spec univ x
  rw [(mem_piAntidiag.1 hx).1] at s
  have s' : (∏ i, ((x i)! : ℝ)) * Nat.multinomial univ x = t ! := by exact_mod_cast s
  have p : (∏ i, ((x i)! : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
  have q : (t ! : ℝ) ≠ 0 := by positivity
  rw [h, ← s'] at *
  have := (mul_ne_zero_iff.1 q).2
  field_simp

/-- A fibre of the total number is a finite set. -/
lemma sumFibre {n : ℕ} (f : (Fin n → ℕ) → ℝ) (t : ℕ) :
    HasSum (fun x : (total : (Fin n → ℕ) → ℕ) ⁻¹' {t} => f x) (∑ x ∈ piAntidiag univ t, f x) := by
  have e : (total ⁻¹' {t} : Set (Fin n → ℕ)) = ↑(piAntidiag (univ : Finset (Fin n)) t) := by
    ext x; simp [total]
  rw [e]
  exact Finset.hasSum _ f

/-- The sum of `h` over a fibre is `n^t/t!`. -/
lemma sum_h {n : ℕ} (t : ℕ) :
    HasSum (fun x : (total : (Fin n → ℕ) → ℕ) ⁻¹' {t} => h (n := n) x) ((n : ℝ) ^ t / t !) := by
  have := multinomial (fun _ : Fin n => (1 : ℝ)) t
  simp only [one_pow, prod_const_one, mul_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at this
  rw [← this]
  exact sumFibre h t

/-- Step 1: the total number is sufficient with the kernel `κ`. -/
lemma isKernel {n : ℕ} (hn : 2 ≤ n) : IsKernel (calls n) total (κ (n := n)) := by
  have pf : ProductFormula (calls n) total
      (fun l t => Real.exp (-(n * (l.1 : ℝ))) * (l.1 : ℝ) ^ (t : ℕ)) h :=
    ⟨fun l t => by positivity, h_nonneg, mass⟩
  convert toKernel pf using 1
  funext x
  have hs := sum_h (n := n) (total x)
  have hH : H total (h (n := n)) (total x) = ENNReal.ofReal ((n : ℝ) ^ total x / (total x)!) := by
    rw [H, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => h_nonneg _) hs.summable, hs.tsum_eq]
  have pos : 0 < (n : ℝ) ^ total x / (total x)! := by positivity
  rw [kernel, hH, ite_eq_right (by simp [pos]), ENNReal.toReal_ofReal pos.le, κ, h]
  field_simp

variable {n : ℕ} (hn : 2 ≤ n)

/-- The first hour. -/
def first : Fin n := ⟨0, by omega⟩

/-- The crude estimator. -/
def S (x : Fin n → ℕ) : ℝ := if x (first hn) = 0 then 1 else 0

/-- Step 2: the average of `S` is `(1-1/n)^t`. -/
lemma averageS (t : ℕ) : average total κ (S hn) t = (1 - 1 / (n : ℝ)) ^ t := by
  have hs := sumFibre (fun x => κ x * S hn x) t
  unfold RaoBlackwell.average
  rw [ite_eq_left (summable_abs_iff.2 hs.summable), hs.tsum_eq]
  have e : ∀ x ∈ piAntidiag univ t, κ x * S hn x =
      (t ! / (n : ℝ) ^ t) * (h x * ∏ i, (if i = first hn then (0 : ℝ) else 1) ^ x i) := by
    intro x hx
    have ht : total x = t := (mem_piAntidiag.1 hx).1
    have p : ∏ i, (if i = first hn then (0 : ℝ) else 1) ^ x i = S hn x := by
      rw [prod_eq_single (first hn) (fun i _ hi => by simp [hi]) (by simp)]
      by_cases h0 : x (first hn) = 0 <;> simp [S, h0]
    rw [p, κ, h, ht]
    ring
  rw [sum_congr rfl e, ← mul_sum, multinomial]
  have : ∑ i, (if i = first hn then (0 : ℝ) else 1) = n - 1 := by
    have : ∀ i, (if i = first hn then (0 : ℝ) else 1) = 1 - if i = first hn then 1 else 0 := by
      intro i; split_ifs <;> simp
    simp_rw [this, sum_sub_distrib]
    simp
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [this, show 1 - 1 / (n : ℝ) = (n - 1) / n by field_simp, div_pow]
  field_simp

/-- The crude estimator is unbiased. -/
lemma unbiasedS : IsUnbiased (calls n) (fun l => Real.exp (-l.1)) (S hn) := by
  have b (x : Fin n → ℕ) : ‖S hn x‖ ≤ 1 := by unfold S; split_ifs <;> simp
  refine ⟨.of_discrete, fun l => Integrable.of_bound
    Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall b), fun l => ?_⟩
  have := integral_comp_eval (μ := fun _ : Fin n => poissonMeasure l.1) (i := first hn)
    (f := fun k : ℕ => if k = 0 then (1 : ℝ) else 0) Measurable.of_discrete.aestronglyMeasurable
  change ∫ x, S hn x ∂_ = _ at this
  rw [this]
  have e : (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) = indicator {0} 1 := by
    funext k; simp [indicator_apply]
  rw [e, integral_indicator_one (measurableSet_singleton 0), poissonMeasure_real_singleton]
  simp

/-- x.prob.statistics.quiet-hour.solution. The kernel is the conditional law of the list given the
total number, `S` is unbiased, its average is `(1-1/n)^T`; this estimator is unbiased for `e^{-λ}`
and has a smaller mean square error than `S` for every `λ > 0`. -/
theorem quietHour :
    IsKernel (calls n) total (κ (n := n)) ∧
    IsUnbiased (calls n) (fun l => Real.exp (-l.1)) (S hn) ∧
    (∀ t, average total κ (S hn) t = (1 - 1 / (n : ℝ)) ^ t) ∧
    IsUnbiased (calls n) (fun l => Real.exp (-l.1)) (fun x => (1 - 1 / (n : ℝ)) ^ total x) ∧
    ∀ l, ∫ x, ((1 - 1 / (n : ℝ)) ^ total x - Real.exp (-l.1)) ^ 2 ∂calls n l <
      ∫ x, (S hn x - Real.exp (-l.1)) ^ 2 ∂calls n l := by
  have hk := isKernel hn
  have b (x : Fin n → ℕ) : ‖S hn x ^ 2‖ ≤ 1 := by unfold S; split_ifs <;> simp
  obtain ⟨r1, r2⟩ := raoBlackwell (S := S hn) hk (fun l => Integrable.of_bound
    Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall b)) (fun l => Real.exp (-l.1))
  simp_rw [averageS hn] at r1 r2
  refine ⟨hk, unbiasedS hn, averageS hn, r2 (unbiasedS hn), fun l => (r1 l).2.2.2.2 fun hae => ?_⟩
  -- one call, in the first hour
  let x : Fin n → ℕ := Pi.single (first hn) 1
  have ht : total x = 1 := by simp [total, x]
  have hpos : 0 < (calls n l).real {x} := by
    rw [mass]
    have : 0 < (l.1 : ℝ) := l.2
    have : 0 < h x := by unfold h; positivity
    positivity
  have hx : S hn x = (1 - 1 / (n : ℝ)) ^ total x := by
    by_contra hne
    have z : calls n l {x} = 0 := measure_mono_null (by simpa using hne) (ae_iff.1 hae)
    simp [Measure.real, z] at hpos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : 1 / (n : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  rw [ht, pow_one, S, ite_eq_right (by simp [x])] at hx
  linarith

end Arche.Lessons.Statistics.QuietHour

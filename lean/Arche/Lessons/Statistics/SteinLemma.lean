import Arche.Lessons.Statistics.Defs
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter Topology Real
open Arche.Lessons.Statistics.Defs
noncomputable section
namespace Arche.Lessons.Statistics.SteinLemma

/-- The normal density with the mean `m` and the variance `s²`. -/
def f (m s z : ℝ) : ℝ := 1 / (s * √(2 * π)) * exp (-(z - m) ^ 2 / (2 * s ^ 2))

variable {m s : ℝ}

lemma f_pos (hs : 0 < s) (z : ℝ) : 0 < f m s z := by unfold f; positivity

lemma f_continuous : Continuous (f m s) := by unfold f; fun_prop

/-- `(z-m) f(z)` is integrable. -/
lemma dev_integrable (hs : 0 < s) : Integrable fun z => (z - m) * f m s z := by
  have h := ((integrable_mul_exp_neg_mul_sq (b := 1 / (2 * s ^ 2)) (by positivity)).comp_sub_right
    m).const_mul (1 / (s * √(2 * π)))
  refine h.congr (.of_forall fun z => ?_)
  simp only [f]
  rw [show -(z - m) ^ 2 / (2 * s ^ 2) = -(1 / (2 * s ^ 2)) * (z - m) ^ 2 by ring]
  ring

/-- The function `-s² f` has the derivative `(z-m) f(z)`. -/
lemma f_deriv (hs : 0 < s) (z : ℝ) : HasDerivAt (fun z => -s ^ 2 * f m s z) ((z - m) * f m s z) z := by
  unfold f
  have h : HasDerivAt (fun z => -(z - m) ^ 2 / (2 * s ^ 2)) (-(2 * (z - m)) / (2 * s ^ 2)) z := by
    have := (((hasDerivAt_id z).sub_const m).pow 2).neg.div_const (2 * s ^ 2)
    simpa using this
  convert (h.exp.const_mul (1 / (s * √(2 * π)))).const_mul (-s ^ 2) using 1
  field_simp

lemma f_top (hs : 0 < s) {l : Filter ℝ} (hl : Tendsto (fun z => (z - m) ^ 2) l atTop) :
    Tendsto (fun z => -s ^ 2 * f m s z) l (𝓝 0) := by
  unfold f
  have h : Tendsto (fun z => -(z - m) ^ 2 / (2 * s ^ 2)) l atBot :=
    (tendsto_neg_atTop_atBot.comp hl).atBot_div_const (by positivity)
  simpa using ((tendsto_exp_atBot.comp h).const_mul (1 / (s * √(2 * π)))).const_mul (-s ^ 2)

/-- Step 1: the upper tail. -/
lemma upper (hs : 0 < s) (u : ℝ) : ∫ z in Ioi u, (z - m) * f m s z = s ^ 2 * f m s u := by
  have t : Tendsto (fun z => (z - m) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-m) tendsto_id)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => f_deriv hs z)
    (dev_integrable hs).integrableOn (f_top hs t)]
  ring

/-- Step 1: the lower tail. -/
lemma lower (hs : 0 < s) (u : ℝ) : ∫ z in Iic u, (m - z) * f m s z = s ^ 2 * f m s u := by
  have t : Tendsto (fun z => (z - m) ^ 2) atBot atTop := by
    have := (tendsto_pow_atTop two_ne_zero).comp (tendsto_neg_atBot_atTop.comp
      (tendsto_atBot_add_const_right _ (-m) (tendsto_id (α := ℝ))))
    refine this.congr fun z => ?_
    simp only [Function.comp_apply, id]; ring
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (fun z _ => f_deriv (m := m) hs z)
    (dev_integrable hs).integrableOn (a := u) (f_top hs t)
  have e : ∀ z, (m - z) * f m s z = -((z - m) * f m s z) := fun z => by ring
  simp_rw [e]
  rw [integral_neg, h]; ring

/-- The exchange of two integrals over a set `T` of the plane on which `a ≥ 0`. With `|b|` in place
of `b` all functions are nonnegative, and this gives the integrability. -/
lemma exchange {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) {a b φ : ℝ → ℝ} (ha : Integrable a)
    (hac : Measurable a) (hb : Measurable b) (h0 : ∀ q ∈ T, 0 ≤ a q.1)
    (hφ : ∀ u, ∫ z, T.indicator (fun q => a q.1) (z, u) = φ u)
    (hi : Integrable fun u => b u * φ u) :
    Integrable (fun z => ∫ u, T.indicator (fun q => a q.1 * b q.2) (z, u)) ∧
      ∫ z, ∫ u, T.indicator (fun q => a q.1 * b q.2) (z, u) = ∫ u, b u * φ u := by
  have split (z u : ℝ) : T.indicator (fun q => a q.1 * b q.2) (z, u) =
      b u * T.indicator (fun q => a q.1) (z, u) := by
    by_cases h : (z, u) ∈ T <;> simp [h, mul_comm]
  have nn (z u : ℝ) : 0 ≤ T.indicator (fun q => a q.1) (z, u) := indicator_nonneg h0 _
  have sec (u : ℝ) : Integrable fun z => T.indicator (fun q => a q.1) (z, u) :=
    ha.mono ((hac.comp measurable_fst).indicator hT |>.comp measurable_prodMk_right).aestronglyMeasurable
      (.of_forall fun z => by by_cases h : (z, u) ∈ T <;> simp [h])
  have φ0 (u : ℝ) : 0 ≤ φ u := by rw [← hφ]; exact integral_nonneg fun z => nn z u
  have I : Integrable (fun q : ℝ × ℝ => T.indicator (fun q => a q.1 * b q.2) q)
      (volume.prod volume) := by
    refine (integrable_prod_iff' (((hac.comp measurable_fst).mul
      (hb.comp measurable_snd)).indicator hT).aestronglyMeasurable).2 ⟨.of_forall fun u => ?_, ?_⟩
    · exact ((sec u).const_mul (b u)).congr (.of_forall fun z => (split z u).symm)
    · refine hi.norm.congr (.of_forall fun u => ?_)
      have e (z : ℝ) : ‖T.indicator (fun q => a q.1 * b q.2) (z, u)‖ =
          ‖b u‖ * T.indicator (fun q => a q.1) (z, u) := by
        rw [split, norm_mul, Real.norm_of_nonneg (nn z u)]
      refine Eq.trans ?_ (integral_congr_ae (.of_forall fun z => e z)).symm
      change ‖b u * φ u‖ = _
      rw [integral_const_mul, hφ, norm_mul, Real.norm_of_nonneg (φ0 u)]
  refine ⟨I.integral_prod_left, ?_⟩
  rw [integral_integral_swap I]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [split]
  rw [integral_const_mul, hφ]

section
variable {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hg' : Continuous (deriv g))
include hg hg'

lemma ftc (a b : ℝ) : ∫ u in a..b, deriv g u = g b - g a :=
  intervalIntegral.integral_deriv_eq_sub (fun x _ => hg x) (hg'.intervalIntegrable _ _)

/-- Step 2: the part `z > m`. -/
lemma right (hs : 0 < s) (hi : Integrable fun u => deriv g u * f m s u) :
    Integrable ((Ioi m).indicator fun z => (z - m) * f m s z * (g z - g m)) ∧
      ∫ z, (Ioi m).indicator (fun z => (z - m) * f m s z * (g z - g m)) z =
        s ^ 2 * ∫ u in Ioi m, deriv g u * f m s u := by
  let T : Set (ℝ × ℝ) := {q | m < q.2 ∧ q.2 ≤ q.1}
  have hT : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have hφ (u : ℝ) : ∫ z, T.indicator (fun q => (q.1 - m) * f m s q.1) (z, u) =
      (Ioi m).indicator (fun u => s ^ 2 * f m s u) u := by
    by_cases hu : m < u
    · have e : (fun z => T.indicator (fun q => (q.1 - m) * f m s q.1) (z, u)) =
          (Ici u).indicator fun z => (z - m) * f m s z := by
        funext z; by_cases hz : u ≤ z <;> simp [T, hu, hz]
      rw [e, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, upper hs]
      simp [hu]
    · simp [T, hu]
  have e2 (u : ℝ) : deriv g u * (Ioi m).indicator (fun u => s ^ 2 * f m s u) u =
      (Ioi m).indicator (fun u => s ^ 2 * (deriv g u * f m s u)) u := by
    by_cases hu : m < u <;> simp [hu]; ring
  have key := exchange hT (dev_integrable (m := m) hs) (by have := f_continuous (m := m) (s := s); fun_prop)
    hg'.measurable (fun q hq => mul_nonneg (sub_nonneg.2 (hq.1.trans_le hq.2).le) (f_pos hs _).le) hφ
    (by simp_rw [e2]; exact (hi.const_mul _).indicator measurableSet_Ioi)
  have e1 : (fun z => ∫ u, T.indicator (fun q => (q.1 - m) * f m s q.1 * deriv g q.2) (z, u)) =
      (Ioi m).indicator fun z => (z - m) * f m s z * (g z - g m) := by
    funext z
    by_cases hz : m < z
    · have e : (fun u => T.indicator (fun q => (q.1 - m) * f m s q.1 * deriv g q.2) (z, u)) =
          (Ioc m z).indicator fun u => (z - m) * f m s z * deriv g u := by
        funext u; by_cases hu : m < u ∧ u ≤ z <;> simp [T, hu]
      rw [e, integral_indicator measurableSet_Ioc, integral_const_mul,
        ← intervalIntegral.integral_of_le hz.le, ftc hg hg']
      simp [hz]
    · have e : (fun u => T.indicator (fun q => (q.1 - m) * f m s q.1 * deriv g q.2) (z, u)) =
          fun _ => 0 := by
        funext u
        exact indicator_of_notMem (fun h : m < u ∧ u ≤ z => hz (h.1.trans_le h.2)) _
      rw [e]; simp [hz]
  rw [e1] at key
  refine ⟨key.1, key.2.trans ?_⟩
  simp_rw [e2]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul]

/-- Step 2: the part `z < m`, in the same way. -/
lemma left (hs : 0 < s) (hi : Integrable fun u => deriv g u * f m s u) :
    Integrable ((Iio m).indicator fun z => (z - m) * f m s z * (g z - g m)) ∧
      ∫ z, (Iio m).indicator (fun z => (z - m) * f m s z * (g z - g m)) z =
        s ^ 2 * ∫ u in Iic m, deriv g u * f m s u := by
  let T : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ q.2 ≤ m}
  have hT : MeasurableSet T :=
    (measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  have hφ (u : ℝ) : ∫ z, T.indicator (fun q => (m - q.1) * f m s q.1) (z, u) =
      (Iic m).indicator (fun u => s ^ 2 * f m s u) u := by
    by_cases hu : u ≤ m
    · have e : (fun z => T.indicator (fun q => (m - q.1) * f m s q.1) (z, u)) =
          (Iio u).indicator fun z => (m - z) * f m s z := by
        funext z; by_cases hz : z < u <;> simp [T, hu, hz]
      rw [e, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio, lower hs]
      simp [hu]
    · simp [T, hu]
  have e2 (u : ℝ) : deriv g u * (Iic m).indicator (fun u => s ^ 2 * f m s u) u =
      (Iic m).indicator (fun u => s ^ 2 * (deriv g u * f m s u)) u := by
    by_cases hu : u ≤ m <;> simp [hu]; ring
  have key := exchange hT (a := fun z => (m - z) * f m s z)
    ((dev_integrable (m := m) hs).neg.congr (.of_forall fun z => by simp only [Pi.neg_apply]; ring))
    (by have := f_continuous (m := m) (s := s); fun_prop)
    hg'.measurable (fun q hq => mul_nonneg (sub_nonneg.2 (hq.1.le.trans hq.2)) (f_pos hs _).le) hφ
    (by simp_rw [e2]; exact (hi.const_mul _).indicator measurableSet_Iic)
  have e1 : (fun z => ∫ u, T.indicator (fun q => (m - q.1) * f m s q.1 * deriv g q.2) (z, u)) =
      (Iio m).indicator fun z => (z - m) * f m s z * (g z - g m) := by
    funext z
    by_cases hz : z < m
    · have e : (fun u => T.indicator (fun q => (m - q.1) * f m s q.1 * deriv g q.2) (z, u)) =
          (Ioc z m).indicator fun u => (m - z) * f m s z * deriv g u := by
        funext u; by_cases hu : z < u ∧ u ≤ m <;> simp [T, hu]
      rw [e, integral_indicator measurableSet_Ioc, integral_const_mul,
        ← intervalIntegral.integral_of_le hz.le, ftc hg hg']
      simp only [mem_Iio, hz, indicator_of_mem]; ring
    · have e : (fun u => T.indicator (fun q => (m - q.1) * f m s q.1 * deriv g q.2) (z, u)) =
          fun _ => 0 := by
        funext u
        exact indicator_of_notMem (fun h : z < u ∧ u ≤ m => hz (h.1.trans_le h.2)) _
      rw [e]; simp [hz]
  rw [e1] at key
  refine ⟨key.1, key.2.trans ?_⟩
  simp_rw [e2]
  rw [integral_indicator measurableSet_Iic, integral_const_mul]

/-- Step 2: the function without its value at the mean. -/
lemma centred (hs : 0 < s) (hi : Integrable fun u => deriv g u * f m s u) :
    Integrable (fun z => (z - m) * f m s z * (g z - g m)) ∧
      ∫ z, (z - m) * f m s z * (g z - g m) = s ^ 2 * ∫ u, deriv g u * f m s u := by
  obtain ⟨a, b⟩ := right hg hg' hs hi
  obtain ⟨c, d⟩ := left hg hg' hs hi
  have e : (fun z => (z - m) * f m s z * (g z - g m)) = fun z =>
      (Ioi m).indicator (fun z => (z - m) * f m s z * (g z - g m)) z +
      (Iio m).indicator (fun z => (z - m) * f m s z * (g z - g m)) z := by
    funext z
    rcases lt_trichotomy z m with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  rw [e]
  refine ⟨a.add c, ?_⟩
  rw [integral_add a c, b, d, ← mul_add, add_comm, ← compl_Iic,
    integral_add_compl measurableSet_Iic hi]

end

/-- Step 3: `Z - m` has the expectation `0`. -/
lemma dev_zero (hs : 0 < s) : ∫ z, (z - m) * f m s z = 0 := by
  rw [← integral_add_compl measurableSet_Iic (dev_integrable (m := m) hs), compl_Iic, upper hs]
  have l := lower (m := m) hs m
  have e : ∀ z, (m - z) * f m s z = -((z - m) * f m s z) := fun z => by ring
  simp_rw [e] at l
  rw [integral_neg] at l
  linarith

/-- prob.statistics.stein-lemma.proof. `Q` is the law of `Z`. -/
theorem steinLemma (hs : 0 < s) {Q : Measure ℝ} (hQ : HasDensity volume Q (f m s)) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hg' : Continuous (deriv g)) (hi : Integrable (deriv g) Q) :
    Integrable (fun z => (z - m) * g z) Q ∧
      ∫ z, (z - m) * g z ∂Q = s ^ 2 * ∫ z, deriv g z ∂Q := by
  obtain ⟨a, b⟩ := centred hg hg' hs (hQ.integrable_iff.1 hi)
  have c := (dev_integrable (m := m) hs).const_mul (g m)
  have e : (fun z => (z - m) * g z * f m s z) =
      fun z => (z - m) * f m s z * (g z - g m) + g m * ((z - m) * f m s z) := by
    funext z; ring
  rw [hQ.integrable_iff, hQ.integral_eq, hQ.integral_eq, e]
  refine ⟨a.add c, ?_⟩
  rw [integral_add a c, b, integral_const_mul, dev_zero hs, mul_zero, add_zero]

/-- The normal law of Mathlib has this density. -/
lemma gaussian_density (hs : 0 < s) (m : ℝ) :
    HasDensity volume (ProbabilityTheory.gaussianReal m (s ^ 2).toNNReal) (f m s) := by
  have hv : (s ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  refine ⟨fun z => (f_pos hs z).le, f_continuous.measurable, fun A _ => ?_⟩
  rw [ProbabilityTheory.gaussianReal_apply _ hv]
  refine lintegral_congr fun z => ?_
  rw [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDFReal_def, f]
  simp only [Real.coe_toNNReal _ (sq_nonneg s)]
  congr 2
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le, one_div, mul_comm]

end Arche.Lessons.Statistics.SteinLemma

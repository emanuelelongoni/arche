import Mathlib
import Arche.Lessons.CentralLimit.Moments

/-! Symmetric laws with the density `|x|^(-1-α) / M` on `|x| ≥ δ`, and bounds for the cosine. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.CentralLimit.PowerTail

open scoped Real

/-- `|1 - cos y - y²/2| ≤ y⁴/24` for every real `y`. -/
lemma cosQuartic (y : ℝ) : |1 - Real.cos y - y^2/2| ≤ y^4/24 := by
  have h := (Complex.abs_re_le_norm _).trans (Moments.taylor 4 y)
  have e : (Moments.rest 4 y).re = Real.cos y - 1 + y^2/2 := by
    simp [Moments.rest, Finset.sum_range_succ, Complex.exp_ofReal_mul_I_re, mul_pow,
      Nat.factorial, pow_succ, ← Complex.ofReal_mul]
    ring
  rw [e, show |y|^4 = y^4 from (by decide : Even 4).pow_abs y] at h
  rw [abs_sub_comm, show y^2/2 - (1 - Real.cos y) = Real.cos y - 1 + y^2/2 by ring]
  simpa [Nat.factorial] using h

lemma cosBounds (y : ℝ) : 0 ≤ 1 - Real.cos y ∧ 1 - Real.cos y ≤ 2 ∧ 1 - Real.cos y ≤ y^2 := by
  refine ⟨by linarith [Real.cos_le_one y], by linarith [Real.neg_one_le_cos y], ?_⟩
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := y)]

/-- The density before it is normalised. -/
def w (α δ x : ℝ) : ℝ := if δ ≤ |x| then |x|^(-1-α) else 0

variable {α δ : ℝ}

lemma wMeas : Measurable (w α δ) :=
  Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const
lemma wNonneg (x : ℝ) : 0 ≤ w α δ x := by unfold w; split_ifs <;> positivity
lemma wEven (x : ℝ) : w α δ (-x) = w α δ x := by simp [w]

/-- An integral over the line of a function of `|x|` with the density is twice an integral over a
half line. -/
lemma half (hδ : 0 < δ) (f : ℝ → ℝ) :
    (∫ x, f |x| * w α δ x) = 2 * ∫ x in Ioi δ, f x * x^(-1-α) := by
  have h := integral_comp_abs (f := fun x => f x * (Ici δ).indicator (fun x => x^(-1-α)) x)
  have e (x : ℝ) : f |x| * w α δ x = f |x| * (Ici δ).indicator (fun x => x^(-1-α)) |x| := by
    simp [w, indicator]
  simp_rw [e]
  rw [h]
  congr 1
  have e' : (fun x => f x * (Ici δ).indicator (fun x => x^(-1-α)) x) =
      (Ici δ).indicator (fun x => f x * x^(-1-α)) := by
    funext x; simp only [indicator]; split_ifs <;> simp
  rw [e', setIntegral_indicator measurableSet_Ici, ← integral_Ici_eq_integral_Ioi]
  congr 2
  ext x
  exact ⟨fun h => h.2, fun h => ⟨hδ.trans_le h, h⟩⟩

lemma evenInt {f : ℝ → ℝ} (h : IntegrableOn f (Ioi 0)) : Integrable (fun x => f |x|) := by
  have i := (integrable_indicator_iff measurableSet_Ioi).mpr h
  refine (i.add i.comp_neg).congr ?_
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp [indicator, h, h.le, abs_of_neg h]
  · simp [indicator, h, h.le, abs_of_pos h]

lemma wInt (hα : 0 < α) (hδ : 0 < δ) : Integrable (w α δ) := by
  have i : IntegrableOn (fun x : ℝ => x^(-1-α)) (Ici δ) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by linarith) hδ)
  have j : IntegrableOn ((Ici δ).indicator (fun x : ℝ => x^(-1-α))) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ici).mpr i).integrableOn
  have h := evenInt j
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [w, indicator]

/-- The mass. -/
def M (α δ : ℝ) := ∫ x, w α δ x

lemma mass (hα : 0 < α) (hδ : 0 < δ) : M α δ = 2 * δ^(-α) / α := by
  have h := half (α := α) hδ (fun _ => 1)
  simp only [one_mul] at h
  rw [M, h, integral_Ioi_rpow_of_lt (by linarith) hδ, show -1-α+1 = -α by ring]
  field_simp

lemma massPos (hα : 0 < α) (hδ : 0 < δ) : 0 < M α δ := by rw [mass hα hδ]; positivity

/-- The law with the density `|x|^(-1-α) / M` on `|x| ≥ δ`. -/
def law (α δ : ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (w α δ x / M α δ)

lemma lawProb (hα : 0 < α) (hδ : 0 < δ) : IsProbabilityMeasure (law α δ) := ⟨by
  have p := massPos hα hδ
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((wInt hα hδ).div_const _)
      (Eventually.of_forall fun x => div_nonneg (wNonneg x) p.le), integral_div]
  change ENNReal.ofReal (M α δ / M α δ) = 1
  rw [div_self p.ne', ENNReal.ofReal_one]⟩

lemma lawMean (hα : 0 < α) (hδ : 0 < δ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ x, f x ∂law α δ) = ∫ x, (w α δ x / M α δ) • f x := by
  have p := massPos hα hδ
  rw [law, integral_withDensity_eq_integral_toReal_smul (wMeas.div_const _).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only []; rw [ENNReal.toReal_ofReal (div_nonneg (wNonneg x) p.le)])

lemma lawIntegrable (hα : 0 < α) (hδ : 0 < δ) (f : ℝ → ℝ) :
    Integrable f (law α δ) ↔ Integrable (fun x => f x * (w α δ x / M α δ)) := by
  have p := massPos hα hδ
  rw [law, integrable_withDensity_iff (wMeas.div_const _).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (wNonneg _) p.le)]

lemma gapInt (hα : 0 < α) (hδ : 0 < δ) (t : ℝ) :
    Integrable (fun x => (1 - Real.cos (t*x)) * w α δ x) :=
  (wInt hα hδ).bdd_mul (by fun_prop) (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cosBounds _).1]; exact (cosBounds _).2.1)

lemma oddMean {f : ℝ → ℝ} (h : ∀ x, f (-x) = -f x) : (∫ x, f x) = 0 := by
  have e := integral_neg_eq_self f volume
  simp_rw [h, integral_neg] at e
  linarith

/-- The characteristic function is real, by symmetry. -/
lemma lawChar (hα : 0 < α) (hδ : 0 < δ) (t : ℝ) : charFun (law α δ) t =
    ((1 - (∫ x, (1 - Real.cos (t*x)) * w α δ x) / M α δ : ℝ) : ℂ) := by
  have p := massPos hα hδ
  have iw := (wInt hα hδ).div_const (M α δ)
  have ic : Integrable (fun x => w α δ x / M α δ * Real.cos (t*x)) :=
    iw.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun x => Real.abs_cos_le_one _)
  have is : Integrable (fun x => w α δ x / M α δ * Real.sin (t*x)) :=
    iw.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun x => Real.abs_sin_le_one _)
  have zero : (∫ x, w α δ x / M α δ * Real.sin (t*x)) = 0 := oddMean fun x => by
    rw [wEven, mul_neg, Real.sin_neg, mul_neg]
  have e (x : ℝ) : (w α δ x / M α δ) • Complex.exp (t*x*Complex.I) =
      ((w α δ x / M α δ * Real.cos (t*x) : ℝ) : ℂ) +
        ((w α δ x / M α δ * Real.sin (t*x) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.real_smul]
    push_cast
    ring
  rw [charFun_apply_real, lawMean hα hδ]
  simp_rw [e]
  have ic' : Integrable (fun x => ((w α δ x / M α δ * Real.cos (t*x) : ℝ) : ℂ)) := ic.ofReal
  have is' : Integrable (fun x => ((w α δ x / M α δ * Real.sin (t*x) : ℝ) : ℂ) * Complex.I) :=
    Integrable.mul_const (f := fun x => ((w α δ x / M α δ * Real.sin (t*x) : ℝ) : ℂ)) is.ofReal _
  rw [integral_add ic' is', integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, zero, Complex.ofReal_zero, zero_mul, add_zero]
  congr 1
  have h : (∫ x, w α δ x / M α δ * Real.cos (t*x)) =
      ∫ x, (w α δ x / M α δ - (1 - Real.cos (t*x)) * w α δ x / M α δ) :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)
  rw [h, integral_sub iw ((gapInt hα hδ t).div_const _), integral_div, integral_div]
  congr 1
  exact div_self p.ne'

end Arche.Lessons.CentralLimit.PowerTail

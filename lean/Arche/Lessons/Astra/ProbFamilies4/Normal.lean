import Mathlib

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
namespace Arche.Lessons.Astra.ProbFamilies4.Normal
noncomputable section

/-- With variance one the base law is N(0,1). -/
def UnitVariance : Prop :=
  gaussianReal 0 1 = volume.withDensity (fun x : ℝ =>
    ENNReal.ofReal (1 / √(2 * π) * exp (-x^2/2))) ∧
  Measurable (fun x : ℝ => x) ∧
  ∀ m : ℝ, Integrable (fun x => exp (m*x)) (gaussianReal 0 1) ∧
    log (∫ x, exp (m*x) ∂gaussianReal 0 1) = m^2/2 ∧
    gaussianReal m 1 = (gaussianReal 0 1).withDensity
      (fun x => ENNReal.ofReal (exp (m*x - m^2/2))) ∧
    ∀ (n : ℕ) (x : Fin n → ℝ),
      (∏ i, exp (m*x i - m^2/2)) = exp (m * (∑ i, x i) - n * (m^2/2))

private theorem fixed : UnitVariance := by
  refine ⟨?_, measurable_id, fun m => ⟨integrable_exp_mul_gaussianReal _, ?_, ?_, ?_⟩⟩
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    apply withDensity_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, one_div]
  · change log (mgf id (gaussianReal 0 1) m) = _
    simp [mgf_id_gaussianReal]
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    congr 1
    funext x
    rw [Pi.mul_apply, gaussianPDF, gaussianPDF,
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← exp_add]
    rw [show -(x - m)^2/2 = -x^2/2 + (m*x - m^2/2) by ring]
  · intro n x
    rw [← exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp

def exponent (a b x : ℝ) := a*x + b*x^2

def A (m : ℝ) (v : ℝ≥0) := m^2 / (2*v) + log (√(2*π*v))

private theorem form (m : ℝ) (v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal m v x =
      exp (exponent (m/v) (-1/(2*v)) x - A m v) := by
  have hp : (0 : ℝ) < v := by exact_mod_cast hv
  have eq : exponent (m/v) (-1/(2*v)) x - A m v =
      -(x-m)^2 / (2*v) - log (√(2*π*v)) := by
    unfold exponent A
    field_simp
    ring
  rw [eq, exp_sub, exp_log (by positivity), gaussianPDFReal]
  ring

private theorem partition (m : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    Integrable (fun x => exp (exponent (m/v) (-1/(2*v)) x)) ∧
    log (∫ x, exp (exponent (m/v) (-1/(2*v)) x)) = A m v := by
  have eq (x : ℝ) : exp (exponent (m/v) (-1/(2*v)) x) = exp (A m v) * gaussianPDFReal m v x := by
    rw [form m v hv, ← exp_add, add_sub_cancel]
  simp_rw [eq]
  refine ⟨(integrable_gaussianPDFReal _ _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv.ne', mul_one, log_exp]

def Domain : Prop :=
  ∀ a b : ℝ, (Integrable (fun x => exp (exponent a b x)) ↔ b < 0) ∧
    (b < 0 ↔ ∃ (m : ℝ) (v : ℝ≥0), 0 < v ∧ a = m/v ∧ b = -1/(2*v))

private theorem domain_iff : Domain := by
  intro a b
  have rep : b < 0 ↔ ∃ (m : ℝ) (v : ℝ≥0), 0 < v ∧ a = m/v ∧ b = -1/(2*v) := by
    constructor
    · intro hb
      have hp : 0 < -1/(2*b) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
      refine ⟨a * (-1/(2*b)), ⟨_, hp.le⟩, hp, ?_, ?_⟩
      · exact (mul_div_cancel_right₀ a hp.ne').symm
      · change b = -1 / (2 * (-1 / (2*b)))
        field_simp
    · rintro ⟨m,v,hv,_,rfl⟩
      have : (0 : ℝ) < v := by exact_mod_cast hv
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  refine ⟨⟨?_, fun hb => ?_⟩, rep⟩
  · intro hi
    by_contra! h
    have impossible (s : Set ℝ) (hs : MeasurableSet s) (hm : volume s = ∞)
        (hp : ∀ x ∈ s, 0 ≤ a*x) : False := by
      have hi' : IntegrableOn (fun _ : ℝ => (1:ℝ)) s := by
        apply hi.restrict.mono' (by fun_prop)
        filter_upwards [ae_restrict_mem hs] with x hx
        rw [norm_one, one_le_exp_iff]
        exact add_nonneg (hp x hx) (mul_nonneg h (sq_nonneg _))
      simp [integrableOn_const_iff, hm] at hi'
    rcases le_total 0 a with ha | ha
    · exact impossible (Ioi 0) measurableSet_Ioi Real.volume_Ioi fun x hx =>
        mul_nonneg ha (le_of_lt (show 0 < x from hx))
    · exact impossible (Iio 0) measurableSet_Iio Real.volume_Iio fun x hx =>
        mul_nonneg_of_nonpos_of_nonpos ha (le_of_lt (show x < 0 from hx))
  · obtain ⟨m,v,hv,rfl,rfl⟩ := rep.mp hb
    exact (partition m v hv).1

def GeneralVariance : Prop :=
  Measurable (fun x : ℝ => (x,x^2)) ∧
  ∀ (m : ℝ) (v : ℝ≥0), 0 < v →
    let a := m / v
    let b := -1 / (2*v : ℝ)
    log (∫ x, exp (exponent a b x)) = A m v ∧
    gaussianReal m v = volume.withDensity
      (fun x => ENNReal.ofReal (exp (exponent a b x - A m v))) ∧
    ∀ (n : ℕ) (x : Fin n → ℝ), (∏ i, gaussianPDFReal m v (x i)) =
      exp (a * (∑ i, x i) + b * (∑ i, x i^2) - n * A m v)

private theorem general : GeneralVariance := by
  refine ⟨by fun_prop, fun m v hv => ⟨(partition m v hv).2, ?_, ?_⟩⟩
  · rw [gaussianReal_of_var_ne_zero _ hv.ne']
    congr 1
    funext x
    rw [gaussianPDF, form m v hv]
  · intro n x
    simp_rw [form m v hv, ← exp_sum, Finset.sum_sub_distrib, exponent,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]

theorem normal : UnitVariance ∧ Domain ∧ GeneralVariance :=
  ⟨fixed, domain_iff, general⟩

end
end Arche.Lessons.Astra.ProbFamilies4.Normal

import Mathlib

namespace Arche.Lessons.Astra.ClaimsHeatWave1.Never
open MeasureTheory Real ProbabilityTheory Set
noncomputable section

def Profile (S : ℝ → ℝ) : Prop :=
  Continuous S ∧ (∀ y ≤ 0, S y = y) ∧ (∀ y ≥ 1, S y = S 1)

def K (ε t : ℝ) (S : ℝ → ℝ) (x y : ℝ) :=
  exp (-(x-y)^2 / (4*ε*t)) * exp (-S y / (2*ε))

def φ (ε t : ℝ) (S : ℝ → ℝ) (x : ℝ) := ∫ y, K ε t S x y

variable {ε t : ℝ} {S : ℝ → ℝ} (he : 0 < ε) (ht : 0 < t) (hS : Profile S)

include hS in
lemma cont (x : ℝ) : Continuous (K ε t S x) := by
  have := hS.1
  unfold K
  fun_prop

include he ht hS in
lemma finite (x : ℝ) : Integrable (K ε t S x) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hS.1.continuousOn
  have h := integrable_exp_neg_mul_sq (b := 1/(4*ε*t)) (by positivity)
  refine Integrable.mono' (((h.comp_sub_left (x-t)).mul_const (exp ((t-2*x)/(4*ε)))).add
    ((h.comp_sub_left x).mul_const (exp (M/(2*ε))))) (cont hS x).aestronglyMeasurable ?_
  filter_upwards with y
  simp only [K, Real.norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (exp_pos _))]
  rcases le_total y 0 with hy | hy
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [hS.2.1 y hy, ← exp_add, ← exp_add]
    apply le_of_eq
    congr 1
    field_simp
    <;> ring
  · apply le_add_of_nonneg_of_le (by positivity)
    have hsy : -S y ≤ M := by
      apply (neg_le_abs _).trans
      rcases le_total y 1 with h' | h'
      · exact hM y ⟨hy,h'⟩
      · rw [hS.2.2 y h']
        exact hM 1 ⟨zero_le_one,le_rfl⟩
    rw [show -(x-y)^2 / (4*ε*t) = -(1/(4*ε*t)) * (x-y)^2 by ring]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (div_le_div_of_nonneg_right hsy (by positivity))) (exp_pos _).le

include he ht hS in
lemma pos (x : ℝ) : 0 < φ ε t S x :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) (cont hS x) (finite he ht hS x)
    (fun y => (mul_pos (exp_pos _) (exp_pos _)).le) (mul_pos (exp_pos _) (exp_pos _)).ne'

def μ (ε t : ℝ) (S : ℝ → ℝ) (k : ℝ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (k * K ε t S 0 y))

include he ht hS in
lemma mass (k : ℝ) : IsFiniteMeasure (μ ε t S k) :=
  isFiniteMeasure_withDensity_ofReal (((finite he ht hS 0).const_mul k).2)

include he ht hS in
lemma transform {k : ℝ} (hk : 0 < k) (s : ℝ) :
    mgf id (μ ε t S k) s = (k * exp (ε*t*s^2)) * φ ε t S (2*ε*t*s) := by
  have hc := cont (ε := ε) (t := t) hS 0
  unfold mgf μ φ
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (by unfold K; positivity), smul_eq_mul, id_eq]
  unfold K
  have heq : exp (-(0-y)^2 / (4*ε*t)) * exp (s*y) =
      exp (ε*t*s^2) * exp (-(2*ε*t*s-y)^2 / (4*ε*t)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
    <;> ring
  linear_combination k * exp (-S y / (2*ε)) * heq

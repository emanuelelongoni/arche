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
  simp only [Pi.add_apply, K, Real.norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (exp_pos _))]
  rcases le_total y 0 with hy | hy
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [hS.2.1 y hy, ← exp_add, ← exp_add]
    apply le_of_eq
    congr 1
    field_simp
    ring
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
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) (cont hS x) (finite he ht hS x)
    (fun _ => (mul_pos (exp_pos _) (exp_pos _)).le) (mul_pos (exp_pos _) (exp_pos _)).ne'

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
    ring
  linear_combination k * exp (-S y / (2*ε)) * heq

lemma unique {m n : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hm : ∀ s, 0 < mgf id m s) (h : mgf id m = mgf id n) : m = n := by
  have hall : integrableExpSet id m = univ := by
    apply eq_univ_of_forall
    intro s
    by_contra hn
    exact (hm s).ne' (mgf_undef hn)
  have hmn : m = 0 ↔ n = 0 := by
    have h₀ := hm 0
    have h₁ := h₀
    rw [h] at h₁
    constructor
    · intro e
      simp [e, mgf] at h₀
    · intro e
      simp [e, mgf] at h₁
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf' h hmn (show z.re ∈ interior (integrableExpSet id m) by
    simp [hall])

include he ht in
theorem certificate {S₁ S₂ : ℝ → ℝ} (h₁ : Profile S₁) (h₂ : Profile S₂)
    (hne : S₁ ≠ S₂) : ¬ ∃ k : ℝ, ∀ x, φ ε t S₁ x / φ ε t S₂ x = k := by
  rintro ⟨k,hk⟩
  have hk' : 0 < k := (hk 0) ▸ div_pos (pos he ht h₁ 0) (pos he ht h₂ 0)
  let := mass he ht h₁ 1
  let := mass he ht h₂ k
  have hm : μ ε t S₁ 1 = μ ε t S₂ k := by
    apply unique
    · intro s
      rw [transform he ht h₁ one_pos]
      exact mul_pos (mul_pos one_pos (exp_pos _)) (pos he ht h₁ _)
    · funext s
      rw [transform he ht h₁ one_pos, transform he ht h₂ hk',
        (div_eq_iff (pos he ht h₂ _).ne').mp (hk _)]
      ring
  have h₁c := cont (ε := ε) (t := t) h₁ 0
  have h₂c := cont (ε := ε) (t := t) h₂ 0
  unfold μ at hm
  rw [withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop),
    Continuous.ae_eq_iff_eq volume (by apply ENNReal.continuous_ofReal.comp; fun_prop) (by apply ENNReal.continuous_ofReal.comp; fun_prop)] at hm
  have hh (y : ℝ) : K ε t S₁ 0 y = k * K ε t S₂ 0 y := by
    have hy := congrArg ENNReal.toReal (congrFun hm y)
    simpa only [one_mul, ENNReal.toReal_ofReal (show 0 ≤ K ε t S₁ 0 y by unfold K; positivity),
      ENNReal.toReal_ofReal (show 0 ≤ k * K ε t S₂ 0 y by unfold K; positivity)] using hy
  have heq : 1 = k := by
    simpa [K, h₁.2.1 0 le_rfl, h₂.2.1 0 le_rfl] using hh 0
  apply hne
  funext y
  specialize hh y
  rw [← heq, one_mul, K, K, mul_right_inj' (exp_pos _).ne', exp_eq_exp,
    div_left_inj₀ (by positivity : 2*ε ≠ 0), neg_inj] at hh
  exact hh

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Never

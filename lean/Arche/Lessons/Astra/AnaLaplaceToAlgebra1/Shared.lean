import Mathlib

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Shared
open MeasureTheory Set Filter
noncomputable section

abbrev Signal := ℝ → ℂ

def Moderate (a : ℝ) (f : Signal) : Prop :=
  0 ≤ a ∧ ContinuousOn f (Ioi 0) ∧ IntegrableOn f (Ioc 0 1) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 1, ‖f t‖ ≤ C * Real.exp (a*t)

def weight (p : ℂ) (t : ℝ) := Complex.exp (-p*t)
def lap (f : Signal) (p : ℂ) := ∫ t in Ioi (0:ℝ), weight p t * f t
def conv (f g : Signal) (t : ℝ) := ∫ s in Ioo (0:ℝ) t, f (t-s)*g s

lemma norm_weight (p : ℂ) (t : ℝ) : ‖weight p t‖ = Real.exp (-p.re*t) := by
  simp [weight, Complex.norm_exp]

lemma weighted {a : ℝ} {f : Signal} (hf : Moderate a f) {p : ℂ} (hp : a < p.re) :
    IntegrableOn (fun t => weight p t * f t) (Ioi 0) := by
  obtain ⟨ha,hc,hi,C,_,hC⟩ := hf
  have hw : Continuous (weight p) := by unfold weight; fun_prop
  have h₁ : IntegrableOn (fun t => weight p t * f t) (Ioc 0 1) :=
    hi.bdd_mul (c := 1) hw.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_weight,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le)
  have h₂ : IntegrableOn (fun t => weight p t * f t) (Ioi 1) := by
    apply Integrable.mono' ((integrableOn_exp_mul_Ioi (show a-p.re < 0 by linarith) 1).const_mul C)
      ((hw.continuousOn.mul (hc.mono (Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Pi.mul_apply,norm_mul,norm_weight]
    refine (mul_le_mul_of_nonneg_left (hC t (le_of_lt (mem_Ioi.mp ht))) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add]
    ring_nf
  simpa [Ioc_union_Ioi_eq_Ioi zero_le_one] using h₁.union h₂

end
end Arche.Lessons.Astra.AnaLaplaceToAlgebra1.Shared

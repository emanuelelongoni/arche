import Arche.Lessons.Astra.AnaWavesCurves1.Coefficients

namespace Arche.Lessons.Astra.AnaWavesCurves1.Parseval
noncomputable section
open _root_.MeasureTheory Set Filter Topology
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaWavesCurves1.Shared
open Arche.Lessons.FourierPointwise.Shared

variable {f : ℝ → ℂ}

lemma two (h : shape f) (n : ℕ) :
    ‖coeff (g f) n‖^2 + ‖coeff (g f) (-n)‖^2 = ‖c f n‖^2 / 2 := by
  obtain ⟨p,q⟩ := Coefficients.pair_coeff h n
  rw [p,q]
  simp only [norm_mul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
  ring

/-- Step 2. Apply Parseval in one variable on the unit period of g.
The zero term contributes nothing when opposite frequencies are paired. -/
theorem squares (h : shape f) :
    HasSum (fun n : ℕ => ‖c f (n+1)‖^2) (2 * ∫ x in (0:ℝ)..1, ‖f x‖^2) := by
  have t := AddCircle.hasSum_sq_fourierCoeffOn (by norm_num) (Reflection.half h)
  simp only [Coefficients.as_interval,Reflection.energy h,
    show (1/2:ℝ)- -(1/2) = 1 by norm_num,inv_one,one_smul] at t
  have r := t.nat_add_neg
  simp only [two h,Coefficients.zero h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero] at r
  have u := r.mul_left 2
  rw [← hasSum_nat_add_iff' 1] at u
  simpa [show ∀ x : ℝ, 2 * (x / 2) = x from fun x => by ring] using u
end
end Arche.Lessons.Astra.AnaWavesCurves1.Parseval


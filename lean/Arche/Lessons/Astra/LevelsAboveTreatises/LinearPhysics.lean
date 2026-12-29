import Mathlib

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearPhysics

open Matrix 
noncomputable section

theorem finite {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (P Q : Matrix n n ℂ) (c : ℂ) (hc : c ≠ 0) : P*Q - Q*P ≠ c • (1:Matrix n n ℂ) := by
  intro h
  have eq := congrArg Matrix.trace h
  rw [trace_sub, trace_mul_comm, sub_self, trace_smul, trace_one, smul_eq_mul] at eq
  exact (mul_ne_zero hc (by exact_mod_cast Fintype.card_ne_zero)) eq.symm

abbrev S := SchwartzMap ℝ ℂ
def Q : S →L[ℂ] S := SchwartzMap.smulLeftCLM ℂ Complex.ofReal
def P (h : ℝ) : S →L[ℂ] S := (-Complex.I * h) • SchwartzMap.derivCLM ℂ ℂ

theorem position (f : S) (x : ℝ) : Q f x = (x:ℂ) * f x :=
  SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal f x

theorem momentum (h : ℝ) (f : S) (x : ℝ) : P h f x = -Complex.I * h * deriv f x := by
  change -Complex.I * h * (SchwartzMap.derivCLM ℂ ℂ f x) = _
  rw [SchwartzMap.derivCLM_apply]

theorem commutator (h : ℝ) (f : S) :
    P h (Q f) - Q (P h f) = (-Complex.I * h) • f := by
  ext x : 1
  change P h (Q f) x - Q (P h f) x = -Complex.I * h * f x
  rw [momentum,position,momentum,show ⇑(Q f) = ⇑Complex.ofRealCLM * ⇑f from funext (position f),
    ((Complex.ofRealCLM.hasDerivAt).mul (f.differentiable x).hasDerivAt).deriv]
  simp
  ring

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearPhysics

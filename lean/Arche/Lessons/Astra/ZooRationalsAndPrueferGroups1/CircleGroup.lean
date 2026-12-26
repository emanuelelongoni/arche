import Mathlib
namespace Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.CircleGroup
open Real
noncomputable section
abbrev T := AddCircle (1 : ℝ)

def E : ℝ →+ Additive Circle where
  toFun t := Additive.ofMul (Circle.exp (2 * π * t))
  map_zero' := by simp
  map_add' s t := by simp [mul_add,Circle.exp_add]


lemma onto : Function.Surjective E := by
  intro z
  obtain ⟨x,hx⟩ := Circle.exp_surjective z.toMul
  refine ⟨x / (2 * π),?_⟩
  change Additive.ofMul (Circle.exp (2 * π * (x / (2 * π)))) = z
  rw [mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0),hx]
  rfl

lemma kernel : E.ker = AddSubgroup.zmultiples (1 : ℝ) := by
  ext t
  rw [AddMonoidHom.mem_ker,AddSubgroup.mem_zmultiples_iff]
  change Circle.exp (2 * π * t) = 1 ↔ _
  rw [Circle.exp_eq_one,mul_comm]
  simp only [zsmul_eq_mul,mul_one,mul_left_inj' (by positivity : 2 * π ≠ 0)]
  exact exists_congr fun _ => eq_comm

def e : T ≃+ Additive Circle :=
  (QuotientAddGroup.quotientAddEquivOfEq kernel.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective E onto)

lemma e_apply (t : ℝ) : (e (t : T)).toMul = Circle.exp (2 * π * t) := rfl

theorem exponential :
    Function.Surjective E ∧ E.ker = AddSubgroup.zmultiples (1 : ℝ) ∧
    ∃ f : T ≃+ Additive Circle, ∀ t : ℝ,
      ((f (t : T)).toMul : ℂ) = Complex.exp (2 * π * Complex.I * t) := by
  refine ⟨onto,kernel,e,fun t => ?_⟩
  rw [e_apply,Circle.coe_exp]
  push_cast
  congr 1
  ring

end
end Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.CircleGroup

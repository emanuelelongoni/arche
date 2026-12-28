import Arche.Lessons.ModularForms.Structure
import Arche.Lessons.ModularForms.FalseWeightTwo
import Arche.Lessons.ModularForms.Delta

namespace Arche.Lessons.Astra.NtModularForms1.Ramanujan

open UpperHalfPlane hiding I
open Real Complex Filter EisensteinSeries ModularForm Derivative
open ModularGroup SlashInvariantForm
open Arche.Lessons.ModularForms
open scoped Manifold MatrixGroups Topology

noncomputable section

def PartA : Prop :=
  ∀ (k : ℤ) (f : ModularForm 𝒮ℒ k), ∃ g : ModularForm 𝒮ℒ (k + 2),
    ∀ z : ℍ, g z = D f z - (k : ℂ) / 12 * E2 z * f z

/-- Step 1. The construction in FalseWeightTwo.corrected checks cancellation at S and
translation at T, then uses the generators and boundedness of the derivative at infinity. -/
theorem partA : PartA := by
  intro k f
  refine ⟨FalseWeightTwo.corrected k f, fun z => ?_⟩
  change serreDerivative k f z = _
  rw [serreDerivative_apply, div_eq_mul_inv]

/-- At E₂ the error enters twice, from the weight and from differentiating the defect.
This calculation adapts the slash calculation in Mathlib's RamanujanFormula. -/
private theorem cancelTwo (γ : SL(2, ℤ)) :
    serreDerivative 1 E2 ∣[(4 : ℤ)] γ = serreDerivative 1 E2 := by
  have smooth : MDiff (D2 γ) := mdifferentiable_const.div (mdifferentiable_denom _) (denom_ne_zero _)
  have diff := normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable (γ := γ)
  rw [E2_slash_action, normalizedDerivOfComplex_sub _ _ E2_mdifferentiable (smooth.const_smul _),
    normalizedDerivOfComplex_smul _ _ smooth] at diff
  have square : serreDerivative 1 E2 = D E2 - (12⁻¹ : ℂ) • E2 ^ 2 := by
    funext z
    simp [pow_two, mul_assoc]
  rw [square, SlashAction.sub_slash, SL_smul_slash, show (4 : ℤ) = (2 : ℕ) * 2 from rfl,
    pow_slash_SL2, E2_slash_action]
  funext z
  have dz := congrFun diff z
  simp [normalizedDerivOfComplex_D2, EisensteinSeries.D2, riemannZeta_two] at dz ⊢
  field_simp at dz ⊢
  linear_combination -6 * dz + 36 * (γ 1 0 : ℂ) ^ 2 * I_sq

private def weightFour : ModularForm 𝒮ℒ 4 where
  toFun := serreDerivative 1 E2
  slash_action_eq' := fun _ ⟨γ,h⟩ => h ▸ slash_action_generators_SL2Z
    (cancelTwo S) (cancelTwo T) γ
  holo' := serreDerivative_mdifferentiable 1 E2_mdifferentiable
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ =>
    (cancelTwo γ).symm ▸
      isBoundedAtImInfty_serreDerivative 1 E2_mdifferentiable isBoundedAtImInfty_E2

/-- Below weight 12 a form is determined by its constant term. For a corrected derivative
of a series starting with 1 that term is -a/12. -/
private lemma identify {k : ℤ} (hk : k < 12) (F G : ModularForm 𝒮ℒ k)
    (a : ℂ) (f : ℍ → ℂ) (eq : ⇑F = serreDerivative a f) (hf : MDiff f)
    (lim : Tendsto f atImInfty (𝓝 1)) (unit : Tendsto (⇑G) atImInfty (𝓝 1)) (z : ℍ) :
    D f z = a / 12 * (E2 z * f z - G z) := by
  have d := isZeroAtImInfty_normalizedDerivOfComplex hf (lim.isBigO_one ℝ)
  have start : Tendsto (⇑F) atImInfty (𝓝 (-(a * 12⁻¹))) := by
    rw [eq]
    simpa using d.sub ((tendsto_E2_atImInfty.const_mul (a * 12⁻¹)).mul lim)
  have c := tendsto_nhds_unique
    (ModularFormClass.tendsto_atImInfty F one_pos one_mem_strictPeriods_SL) start
  have e := Structure.small hk F G unit
  rw [c, eq] at e
  have value := congrFun e z
  rw [serreDerivative_apply, Pi.smul_apply, smul_eq_mul] at value
  linear_combination value

theorem dE2 (z : ℍ) : D E2 z = (E2 z ^ 2 - E₄ z) / 12 := by
  rw [identify (by decide : (4 : ℤ) < 12) weightFour E₄ 1 E2 rfl
    E2_mdifferentiable tendsto_E2_atImInfty tendsto_E_atImInfty]
  ring

theorem dE4 (z : ℍ) : D E₄ z = (E2 z * E₄ z - E₆ z) / 3 := by
  rw [identify (by decide : (6 : ℤ) < 12) (FalseWeightTwo.corrected 4 E₄) E₆ 4 E₄ rfl
    E₄.holo' tendsto_E_atImInfty tendsto_E_atImInfty]
  ring

theorem dE6 (z : ℍ) : D E₆ z = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  have unit : Tendsto (⇑(E₄.pow 2)) atImInfty (𝓝 1) := by
    rw [ModularForm.coe_pow]
    simpa using! (tendsto_E_atImInfty (k := 4)).pow 2
  rw [identify (by decide : (8 : ℤ) < 12) (FalseWeightTwo.corrected 6 E₆) (E₄.pow 2) 6 E₆
    rfl E₆.holo' tendsto_E_atImInfty unit, ModularForm.coe_pow, Pi.pow_apply]
  ring

theorem dDelta (z : ℍ) : D ModularForm.discriminant z = E2 z * ModularForm.discriminant z := by
  have e : ModularForm.discriminant ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] Delta.P := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    rfl
  have h := Delta.logarithm z
  rw [logDeriv_apply, div_eq_iff (Delta.nz z)] at h
  rw [normalizedDerivOfComplex, e.deriv_eq, h]
  change _ = E2 z * Delta.P z
  field_simp

def PartB : Prop :=
  ∀ z : ℍ, D E2 z = (E2 z ^ 2 - E₄ z) / 12 ∧ D E₄ z = (E2 z * E₄ z - E₆ z) / 3 ∧
    D E₆ z = (E2 z * E₆ z - E₄ z ^ 2) / 2 ∧
    D ModularForm.discriminant z = E2 z * ModularForm.discriminant z

theorem partB : PartB := fun z => ⟨dE2 z, dE4 z, dE6 z, dDelta z⟩

end
end Arche.Lessons.Astra.NtModularForms1.Ramanujan

import Arche.Lessons.Astra.NtModularForms1.Series
open UpperHalfPlane hiding I
open ModularForm ModularGroup Complex EisensteinSeries Filter Topology
open scoped Real MatrixGroups Modular
open Arche.Lessons.ModularForms
open HalfPlane (HP)
namespace Arche.Lessons.Astra.NtModularForms1.Identify
open Shared
noncomputable section
local notation "Δ" => ModularForm.discriminant

lemma recognize (k : ℤ) (g : ℂ → ℂ)
    (tr : ∀ z : ℂ, 0 < z.im → g (z+1) = g z)
    (inv : ∀ z : ℂ, 0 < z.im → g (-1/z) = z^k*g z)
    (hol : DifferentiableOn ℂ g HP)
    {c : ℂ} (lim : Tendsto (fun z : ℍ => g z) atImInfty (𝓝 c)) :
    ∃ f : ModularForm 𝒮ℒ k, (∀ z : ℍ, f z = g z) ∧ (qExpansion 1 f).coeff 0 = c := by
  have slash := (Generators.test k (fun z : ℍ => g z)).mpr (by
    constructor
    · intro z
      rw [modular_T_smul]
      simpa [add_comm] using tr z z.im_pos
    · intro z
      rw [modular_S_smul]
      simpa [div_eq_mul_inv] using inv z z.im_pos)
  let f : ModularForm 𝒮ℒ k := {
    toFun := fun z => g z
    slash_action_eq' := by rintro _ ⟨γ,rfl⟩; exact slash γ
    holo' := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      refine hol.congr fun z hz => ?_
      simp [ofComplex_apply_of_im_pos hz]
    bdd_at_cusps' := by
      intro a ha
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at ha
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z ha]
      intro γ _
      rw [slash γ]
      exact lim.isBigO_one ℝ }
  exact ⟨f,fun _ => rfl, tendsto_nhds_unique
    (ModularFormClass.tendsto_atImInfty f one_pos one_mem_strictPeriods_SL) lim⟩

open FourSquaresEisenstein
lemma vLim : Tendsto (fun z : ℍ => V z) atImInfty (𝓝 1) := by
  have h := FourSquaresTheta.θ_limit.comp tendsto_coe_atImInfty
  simpa only [one_pow,W,V] using (h.pow 4).congr (fun z : ℍ => (FourSquaresQuotient.E_eq z.im_pos).symm)

lemma wLim : Tendsto (fun z : ℍ => W z) atImInfty (𝓝 1) := by
  have h := FourSquaresTheta.θ_limit.comp ((up_scale (f := fun z => z+1)
    (c := 1) (d := 0) one_pos (by simp)).comp tendsto_coe_atImInfty)
  simpa only [one_pow,W,V] using (h.pow 4).congr (fun z : ℍ =>
    (FourSquaresQuotient.E_eq (z := (z:ℂ)+1) (by simpa using z.im_pos)).symm)

lemma uLim : Tendsto (fun z : ℍ => U z) atImInfty (𝓝 0) := by
  simpa only [U,sub_self] using vLim.sub wLim

lemma uFirst : Tendsto (fun z : ℍ => U z / cexp (π*I*z)) atImInfty (𝓝 16) := by
  have h := (FourSquaresEisenstein.difference.comp tendsto_coe_atImInfty).div_const (-3)
  rw [show (-48:ℂ) / -3 = 16 by norm_num] at h
  refine h.congr fun z => ?_
  simp only [Function.comp_apply,U,W,V,FourSquaresEisenstein.E]
  rw [show 2*((z:ℂ)+1) = 2*z+2 by ring, shift2,
    show ((z:ℂ)+1)/2 = (z-1)/2+1 by ring, period]
  ring

lemma cFirst : Tendsto (fun z : ℍ => (U z * V z * W z)^2 / Δ z) atImInfty (𝓝 256) := by
  have h := (((uFirst.mul vLim).mul wLim).pow 2).div
    tendsto_atImInfty_tprod_one_sub_eta_q_pow one_ne_zero
  norm_num at h
  refine h.congr fun z => ?_
  rw [discriminant_eq_q_prod, Function.Periodic.qParam, ofReal_one,div_one,
    show 2*π*I*(z:ℂ) = π*I*z + π*I*z by ring, Complex.exp_add]
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev]
  generalize (∏' n : ℕ, (1 - eta_q n (z:ℂ)) ^ 24) = y
  ring

open Series

lemma four (z : ℍ) : E₄ z = U z ^ 2 + U z * W z + W z ^ 2 := by
  obtain ⟨f, hf, h0⟩ := recognize 4 (fun x => U x ^ 2 + U x * W x + W x ^ 2)
    (by
      intro x hx
      rw [(shift hx).1,(shift hx).2.2,V_eq x]
      ring)
    (by
      intro x hx
      rw [(invs hx).1,(invs hx).2.2]
      norm_num
      ring)
    (((holU.pow 2).add (holU.mul holW)).add (holW.pow 2))
    (c := 1) (by
      have t := ((uLim.pow 2).add (uLim.mul wLim)).add (wLim.pow 2)
      norm_num at t
      exact t)
  have e := Structure.small (by decide) f E₄ tendsto_E_atImInfty
  rw [h0, one_smul] at e
  exact (congrFun e z).symm.trans (hf z)

lemma six (z : ℍ) : E₆ z = (U z + V z)*(V z + W z)*(W z - U z)/2 := by
  obtain ⟨f, hf, h0⟩ := recognize 6 (fun x => (U x + V x)*(V x + W x)*(W x - U x)/2)
    (by
      intro x hx
      rw [(shift hx).1,(shift hx).2.1,(shift hx).2.2]
      ring)
    (by
      intro x hx
      rw [(invs hx).1,(invs hx).2.1,(invs hx).2.2]
      norm_num
      ring)
    ((((holU.add holV).mul (holV.add holW)).mul (holW.sub holU)).div_const 2)
    (c := 1) (by
      have t := (((uLim.add vLim).mul (vLim.add wLim)).mul (wLim.sub uLim)).div_const 2
      norm_num at t
      exact t)
  have e := Structure.small (by decide) f E₆ tendsto_E_atImInfty
  rw [h0, one_smul] at e
  exact (congrFun e z).symm.trans (hf z)

lemma twelve (z : ℍ) : Δ z = (U z * V z * W z)^2/256 := by
  obtain ⟨f, hf, h0⟩ := recognize 12 (fun x => (U x * V x * W x)^2)
    (by
      intro x hx
      rw [(shift hx).1,(shift hx).2.1,(shift hx).2.2]
      ring)
    (by
      intro x hx
      rw [(invs hx).1,(invs hx).2.1,(invs hx).2.2]
      norm_num
      ring)
    (((holU.mul holV).mul holW).pow 2)
    (c := 0) (by
      have t := ((uLim.mul vLim).mul wLim).pow 2
      norm_num at t
      exact t)

  let cusp := ModularForm.toCuspForm f h0
  let a := (qExpansion 1 (Structure.quotient cusp)).coeff 0
  have e (x : ℍ) : (U x * V x * W x)^2 / Δ x = a := by
    rw [← hf x]
    exact Structure.weightZero (Structure.quotient cusp) x
  have ha : a = 256 := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun x => (e x).symm) cFirst
  have eq := (div_eq_iff (discriminant_ne_zero z)).mp ((e z).trans ha)
  rw [eq]
  ring

theorem identities (z : ℍ) : E₄ z = U z ^ 2 + U z * W z + W z ^ 2 ∧
    E₆ z = (U z + V z)*(V z + W z)*(W z - U z)/2 ∧
    Δ z = (U z * V z * W z)^2/256 := ⟨four z,six z,twelve z⟩


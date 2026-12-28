import Arche.Lessons.Astra.GeoEight1.Level

set_option autoImplicit false
noncomputable section

open UpperHalfPlane hiding I
open ModularForm ModularGroup Complex EisensteinSeries Filter Topology
open scoped MatrixGroups
open Arche.Lessons.ModularForms
open Arche.Lessons.ModularForms.FourSquaresTheta

namespace Arche.Lessons.Astra.GeoEight1.Identities
open Level

lemma invV (z : ℂ) (hz : z ∈ Paths.H) : V (Paths.invS z) = -z^2 * V z :=
  θ_inv4 hz

open FourSquaresEisenstein in
lemma invW (z : ℂ) (hz : z ∈ Paths.H) : W (Paths.invS z) = -z^2 * U z := by
  change 0 < z.im at hz
  have hc : 0 < (1-1/z).im := by
    simpa [sub_eq_add_neg] using (UpperHalfPlane.mk z hz).im_inv_neg_coe_pos
  have h1 : 0 < (z+1).im := by simpa
  have t : E (z+1) = (4 * F (2*z) - F ((z-1)/2))/3 := by
    rw [FourSquaresEisenstein.E,show 2*(z+1) = 2*z+2 by ring, shift2, show (z+1)/2 = (z-1)/2+1 by ring, period]
  unfold U W V
  rw [show Paths.invS z + 1 = 1 - 1/z by unfold Paths.invS; ring,
    ← FourSquaresQuotient.E_eq hc, ← FourSquaresQuotient.E_eq hz,
    ← FourSquaresQuotient.E_eq h1, t]
  unfold FourSquaresEisenstein.E
  have h := cusp z hz
  unfold FourSquaresEisenstein.E at h
  linear_combination (1/3 : ℂ) * h

lemma invU (z : ℂ) (hz : z ∈ Paths.H) : U (Paths.invS z) = -z^2 * W z := by
  rw [U, invV z hz, invW z hz, U]
  ring

lemma transW (z : ℂ) : W (z+1) = V z := by
  rw [W, V, show z+1+1 = z+2 by ring, θ_two, V]

lemma transU (z : ℂ) : U (z+1) = -U z := by
  rw [U, transW, U, W]
  ring

lemma U_eq (z : ℂ) : V z = U z + W z := by simp [U]

lemma holoV : DifferentiableOn ℂ V Paths.H := θ_holo.pow 4

lemma holoW : DifferentiableOn ℂ W Paths.H := by
  apply holoV.comp (f := fun z => z+1) (by fun_prop)
  intro z hz
  simpa [Paths.H] using hz

lemma holoU : DifferentiableOn ℂ U Paths.H := holoV.sub holoW

lemma limV : Tendsto V up (𝓝 1) := by simpa using! θ_limit.pow 4

lemma limW : Tendsto W up (𝓝 1) :=
  limV.comp (FourSquaresEisenstein.up_scale (f := fun z => z+1) (c := 1) (d := 0)
    one_pos (by simp))

lemma limU : Tendsto U up (𝓝 0) := by simpa using! limV.sub limW

/-- S and T suffice to recognize a modular form. In weights below twelve
the normalized constant term then identifies it uniquely. -/
lemma identify {k : ℤ} (hk : k < 12) (g : ModularForm 𝒮ℒ k)
    (hg : Tendsto (⇑g) atImInfty (𝓝 1)) (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p Paths.H)
    (ht : ∀ z, p (z+1) = p z)
    (hs : ∀ z ∈ Paths.H, p (Paths.invS z) = z^k * p z)
    (hl : Tendsto p up (𝓝 1)) (z : ℂ) (hz : z ∈ Paths.H) :
    g (ofComplex z) = p z := by
  let f (w : ℍ) := p (w : ℂ)
  have lim : Tendsto f atImInfty (𝓝 1) := hl.comp tendsto_coe_atImInfty
  have s : f ∣[k] S = f := by
    funext w
    have e : ((S • w : ℍ) : ℂ) = Paths.invS w := by
      rw [modular_S_smul]; simp [Paths.invS,div_eq_mul_inv]
    rw [SL_slash_apply,denom_S]
    unfold f
    rw [e, hs _ w.im_pos, _root_.zpow_neg, ← div_eq_mul_inv, mul_comm, mul_div_cancel_right₀]
    exact zpow_ne_zero _ w.ne_zero
  have t : f ∣[k] T = f := by
    funext w
    have e : ((T • w : ℍ) : ℂ) = (w : ℂ) + 1 := by rw [modular_T_smul, coe_vadd]; simp [add_comm]
    rw [SL_slash_apply]
    unfold f
    rw [e,ht]
    simp [denom_apply]
  have sl := SlashInvariantForm.slash_action_generators_SL2Z s t
  let F : ModularForm 𝒮ℒ k :=
    { toFun := f
      slash_action_eq' := fun _ ⟨γ,h⟩ => h ▸ sl γ
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        refine hp.congr fun w hw => ?_
        simp [f,ofComplex_apply_of_im_pos hw]
      bdd_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [sl γ]
        exact lim.isBigO_one ℝ }
  have e := Structure.small hk F g hg
  have h0 := tendsto_nhds_unique
    (ModularFormClass.tendsto_atImInfty F one_pos one_mem_strictPeriods_SL)
    (show Tendsto (⇑F) atImInfty (𝓝 1) from lim)
  rw [h0, one_smul] at e
  rw [← e]
  change p (ofComplex z : ℂ) = _
  rw [ofComplex_apply_of_im_pos hz]

lemma four (z : ℂ) (hz : z ∈ Paths.H) :
    e4 z = U z ^ 2 + U z * W z + W z ^ 2 := by
  refine identify (k := 4) (by decide) E₄ tendsto_E_atImInfty
    (fun x => U x ^ 2 + U x * W x + W x ^ 2) ?_ ?_ ?_ ?_ z hz
  · exact ((holoU.pow 2).add (holoU.mul holoW)).add (holoW.pow 2)
  · intro x
    rw [transU,transW,U_eq]
    ring
  · intro x hx
    rw [invU x hx,invW x hx]
    norm_num
    ring
  · simpa using! ((limU.pow 2).add (limU.mul limW)).add (limW.pow 2)

lemma six (z : ℂ) (hz : z ∈ Paths.H) :
    e6 z = (2 * U z + W z) * (W z - U z) * (U z + 2 * W z) / 2 := by
  refine identify (k := 6) (by decide) E₆ tendsto_E_atImInfty
    (fun x => (2 * U x + W x) * (W x - U x) * (U x + 2 * W x) / 2) ?_ ?_ ?_ ?_ z hz
  · exact ((((holoU.const_mul (2:ℂ)).add holoW).mul (holoW.sub holoU)).mul
      (holoU.add (holoW.const_mul (2:ℂ)))).div_const _
  · intro x
    rw [transU,transW,U_eq]
    ring
  · intro x hx
    rw [invU x hx,invW x hx]
    norm_num
    ring
  · have H := ((((limU.const_mul 2).add limW).mul (limW.sub limU)).mul
      (limU.add (limW.const_mul 2))).div_const 2
    norm_num at H
    exact H

lemma disc (z : ℂ) (hz : z ∈ Paths.H) :
    delta z = (U z * V z * W z)^2 / 256 := by
  have he : delta z = (e4 z ^ 3 - e6 z ^ 2) / 1728 :=
    Structure.identity (ofComplex z)
  rw [he, four z hz, six z hz, U_eq]
  ring

end Arche.Lessons.Astra.GeoEight1.Identities

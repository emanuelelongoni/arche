import Mathlib
import Arche.Lessons.ModularForms.EisensteinTwo
open UpperHalfPlane hiding I
open ModularForm ModularFormClass EisensteinSeries ArithmeticFunction Finset
open scoped MatrixGroups ArithmeticFunction.sigma
namespace Arche.Lessons.ModularForms.FalseWeightTwo

-- The constant term determines a form in these weights. Use the cited
-- structure theorem's division by Δ and negative-weight vanishing.
private lemma identified {k : ℤ} (hk : k < 12) (f g : ModularForm 𝒮ℒ k)
    (h : (qExpansion 1 f).coeff 0 = (qExpansion 1 g).coeff 0) : f = g := by
  have hc : (qExpansion 1 (f - g)).coeff 0 = 0 := by
    rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      map_sub, h, sub_self]
  let F := toCuspForm (f - g) hc
  have hz := levelOne_neg_weight_eq_zero (show k - 12 < 0 by omega)
    (CuspForm.discriminantEquiv F)
  apply sub_eq_zero.mp
  ext z
  have he := ModularForm.discriminant_mul_discriminantEquiv_apply F z
  rw [hz, Pi.zero_apply, mul_zero] at he
  exact he.symm


open Complex Filter Derivative Function
open scoped Real Topology
noncomputable section

def slope (z : ℍ) := deriv (⇑E₄ ∘ ofComplex) (z : ℂ)
def c (n : ℕ) : ℂ := 2 * π * I * 240 * n * σ 3 n

lemma series (z : ℍ) :
    HasSum (fun n => c n • Periodic.qParam 1 z ^ n) (slope z) := by
  let a := fun n => (qExpansion 1 E₄).coeff n
  let F := fun (n : ℕ) (w : ℂ) => a n * Periodic.qParam 1 w ^ n
  have hs (w : ℍ) : HasSum (fun n => F n w) (E₄ w) :=
    ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL w
  let b : ℍ := ⟨⟨0,z.im / 2⟩, half_pos z.im_pos⟩
  let U := {w : ℂ | b.im < w.im}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hz : (z : ℂ) ∈ U := half_lt_self z.im_pos
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖F n w‖ ≤ ‖F n b‖ := by
    simp only [F, norm_mul, norm_pow, Periodic.norm_qParam, div_one]
    gcongr _ * ?_ ^ _
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (show b.im ≤ w.im from le_of_lt hw) (by linarith [Real.pi_pos])
  have hd := Complex.hasSum_deriv_of_summable_norm (F := F)
    (hs b).summable.norm (by intro i; unfold F Periodic.qParam; fun_prop) ho hb hz
  have he : (fun w => ∑' n, F n w) =ᶠ[𝓝 (z : ℂ)] (⇑E₄ ∘ ofComplex) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    rw [comp_apply, ofComplex_apply_of_im_pos hw]
    exact (hs ⟨w,hw⟩).tsum_eq
  rw [he.deriv_eq] at hd
  refine hd.congr_fun fun n => ?_
  have ha : a n = if n = 0 then 1 else 240 * (σ 3 n : ℂ) := by
    unfold a
    rw [show E₄ = E (k := 4) (by decide) from rfl, E_qExpansion_coeff _ (by decide)]
    norm_num
  simp only [F, Periodic.qParam, ofReal_one, div_one, ← exp_natCast_mul, smul_eq_mul, c]
  rw [deriv_const_mul _ (by fun_prop), deriv_cexp (by fun_prop)]
  rw [deriv_const_mul _ (by fun_prop), deriv_const_mul _ (by fun_prop), show deriv (fun y : ℂ => y) z = 1 from (hasDerivAt_id _).deriv]
  by_cases hn : n = 0
  · simp [hn]
  · rw [ha, ite_eq_right hn]
    ring

/-- nt.modforms.false-weight-two.witness. A putative weight-six derivative
has zero constant term and hence vanishes, contradicting coefficient one. -/
theorem witness : ¬ ∃ g : ModularForm 𝒮ℒ 6, ⇑g = slope := by
  rintro ⟨g,hg⟩
  have hc : ∀ n, c n = (qExpansion 1 g).coeff n :=
    ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (fun z => by rw [hg]; exact series z)
  have he : g = 0 := by
    apply identified (by decide)
    rw [← hc, FunLike.coe_zero, qExpansion_zero]
    simp [c]
  have h := hc 1
  rw [he, FunLike.coe_zero, qExpansion_zero] at h
  simp [c, Real.pi_ne_zero] at h

/-- nt.modforms.false-weight-two.witness. The extra derivative term at S,
in normalized slash notation. -/
theorem errorTerm (k : ℤ) (f : ModularForm 𝒮ℒ k) :
    normalizedDerivOfComplex f ∣[k+2] ModularGroup.S = normalizedDerivOfComplex f +
      (fun z : ℍ => (k : ℂ) * (2 * π * I)⁻¹ * (1 / z) * f z) := by
  have h := normalizedDerivOfComplex_SL_slash (γ := ModularGroup.S) (k := k)
    (F := ⇑f) f.holo'
  have hf : ⇑f ∣[k] ModularGroup.S = ⇑f := f.slash_action_eq' _ ⟨ModularGroup.S,rfl⟩
  rw [hf] at h
  simpa [ModularGroup.denom_S] using (eq_sub_iff_add_eq.mp h).symm

open ModularGroup SlashInvariantForm

lemma cancel (k : ℤ) (f : ModularForm 𝒮ℒ k) (A : SL(2, ℤ))
    (hA : A = S ∨ A = T) :
    serreDerivative k f ∣[k+2] A = serreDerivative k f := by
  have hf : ⇑f ∣[k] A = ⇑f := f.slash_action_eq' _ ⟨A,rfl⟩
  have hd := normalizedDerivOfComplex_SL_slash (γ := A) (k := k) (F := ⇑f) f.holo'
  rw [hf] at hd
  simp only [serreDerivative_eq, ← smul_eq_mul ((k : ℂ) * 12⁻¹), ← Pi.sub_def,
    ← Pi.mul_def, ← Pi.smul_def]
  rw [SlashAction.sub_slash, add_comm k 2, ModularForm.mul_slash_SL2,
    ModularForm.SL_smul_slash, hf, add_comm 2 k, ← eq_sub_iff_add_eq.mp hd]
  funext z
  have hz := z.ne_zero
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rcases hA with rfl | rfl
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      SL_slash_apply, denom_S, (EisensteinTwo.transformation z).2.2]
    norm_num
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      SL_slash_apply, (EisensteinTwo.transformation z).2.1]
    simp [denom_apply]

def corrected (k : ℤ) (f : ModularForm 𝒮ℒ k) : ModularForm 𝒮ℒ (k+2) where
  toFun := serreDerivative k f
  slash_action_eq' := fun _ ⟨γ,h⟩ => h ▸ slash_action_generators_SL2Z
    (cancel k f S (.inl rfl)) (cancel k f T (.inr rfl)) γ
  holo' := serreDerivative_mdifferentiable k f.holo'
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (cancel k f S (.inl rfl)) (cancel k f T (.inr rfl))]
    exact isBoundedAtImInfty_serreDerivative k f.holo'
      (ModularFormClass.bdd_at_infty f)

/-- nt.modforms.false-weight-two.witness, correction and its weight-four value. -/
theorem correction :
    (∀ (k : ℤ) (f : ModularForm 𝒮ℒ k), ∃ g : ModularForm 𝒮ℒ (k+2),
      ⇑g = serreDerivative k f) ∧ serreDerivative 4 E₄ = (-3⁻¹ : ℂ) • E₆ := by
  refine ⟨fun k f => ⟨corrected k f, rfl⟩, ?_⟩
  let g : ModularForm 𝒮ℒ 6 := corrected 4 E₄
  let t : ModularForm 𝒮ℒ 6 := (-3⁻¹ : ℂ) • E₆
  have hl := tendsto_E_atImInfty (k := 4)
  have hd := isZeroAtImInfty_normalizedDerivOfComplex E₄.holo' (hl.isBigO_one ℝ)
  have hg : Tendsto (⇑g) atImInfty (𝓝 (-3⁻¹ : ℂ)) := by
    change Tendsto (serreDerivative 4 E₄) _ _
    convert hd.sub ((tendsto_E2_atImInfty.const_mul (4 * 12⁻¹)).mul hl) using 2
    · rfl
    · ring
  have ht : Tendsto (⇑t) atImInfty (𝓝 (-3⁻¹ : ℂ)) := by
    simpa only [mul_one] using! (tendsto_E_atImInfty (k := 6)).const_mul (-3⁻¹ : ℂ)
  have h : g = t := identified (by decide) g t
    ((tendsto_nhds_unique (ModularFormClass.tendsto_atImInfty g one_pos one_mem_strictPeriods_SL) hg).trans
      (tendsto_nhds_unique ht (ModularFormClass.tendsto_atImInfty t one_pos one_mem_strictPeriods_SL)))
  exact congrArg DFunLike.coe h


end
end Arche.Lessons.ModularForms.FalseWeightTwo

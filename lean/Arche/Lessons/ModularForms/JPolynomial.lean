import Arche.Lessons.ModularForms.JValues
import Arche.Lessons.ModularForms.Structure
import Arche.Lessons.ModularForms.Delta

open UpperHalfPlane ModularForm EisensteinSeries Filter Polynomial Function.Periodic
open scoped MatrixGroups Topology Manifold
noncomputable section
namespace Arche.Lessons.ModularForms.JPolynomial
open JValues
local notation "Δ" => ModularForm.discriminant
local notation "𝕢" => qParam 1
local notation "B" => Metric.ball (0 : ℂ) 1

/-- The expansions of a modular form, Δ/q and qj as functions of q. -/
def D : ℂ → ℂ := cuspFunction 1 Δ
def R : ℂ → ℂ := dslope D 0
def Js (q : ℂ) : ℂ := cuspFunction 1 E₄ q ^ 3 / R q

lemma q_mem (z : ℍ) : 𝕢 z ∈ B := mem_ball_zero_iff.mpr (norm_qParam_lt_one one_pos z.im_pos)

lemma q_surj {q : ℂ} (hq : q ∈ B) (h0 : q ≠ 0) : ∃ z : ℍ, 𝕢 z = q :=
  ⟨⟨_, im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.mp hq) h0⟩,
    qParam_right_inv one_ne_zero h0⟩

lemma cusp_diff {k : ℤ} (f : ModularForm 𝒮ℒ k) : DifferentiableOn ℂ (cuspFunction 1 f) B :=
  fun _ hq => (ModularFormClass.differentiableAt_cuspFunction f one_pos one_mem_strictPeriods_SL
    (mem_ball_zero_iff.mp hq)).differentiableWithinAt

lemma cusp_eq {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) : cuspFunction 1 f (𝕢 z) = f z :=
  SlashInvariantFormClass.eq_cuspFunction f z one_mem_strictPeriods_SL one_ne_zero

lemma D_diff : DifferentiableOn ℂ D B := cusp_diff (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
lemma D_eq (z : ℍ) : D (𝕢 z) = Δ z := cusp_eq (CuspForm.discriminant : ModularForm 𝒮ℒ 12) z

lemma D_zero : D 0 = 0 := by
  have h : (qExpansion 1 Δ).coeff 0 = 0 :=
    PowerSeries.coeff_of_lt_order 0 (by rw [discriminant_qExpansion_order]; norm_num)
  simpa [qExpansion_coeff, D] using h

lemma R_mul (q : ℂ) : D q = q * R q := by
  have := sub_smul_dslope D 0 q
  rw [D_zero, sub_zero, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma R_diff : DifferentiableOn ℂ R B :=
  (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 one_pos)).mpr D_diff

lemma analytic {f : ℂ → ℂ} (h : DifferentiableOn ℂ f B) {q : ℂ} (hq : q ∈ B) : AnalyticAt ℂ f q :=
  h.analyticAt (Metric.isOpen_ball.mem_nhds hq)

lemma zero_mem : (0 : ℂ) ∈ B := Metric.mem_ball_self one_pos

lemma R_zero : R 0 = 1 := by
  have h := discriminant_qExpansion_coeff_one
  rw [qExpansion_coeff] at h
  simpa [R, D, dslope_same] using h

lemma R_deriv : deriv R 0 = -24 := by
  have h := Delta.initial.2.1
  rw [qExpansion_coeff, show cuspFunction 1 Δ = fun q => q * R q from funext R_mul,
    iteratedDeriv_fun_mul (by fun_prop) (analytic R_diff zero_mem).contDiffAt] at h
  simpa [Finset.sum_range_succ, iteratedDeriv_succ, iteratedDeriv_zero] using h

lemma R_ne {q : ℂ} (hq : q ∈ B) : R q ≠ 0 := by
  by_cases h0 : q = 0
  · rw [h0, R_zero]; exact one_ne_zero
  · obtain ⟨z, hz⟩ := q_surj hq h0
    intro h
    apply discriminant_ne_zero z
    rw [← D_eq, hz, R_mul, h, mul_zero]

lemma Js_diff : DifferentiableOn ℂ Js B :=
  ((cusp_diff E₄).pow 3).div R_diff fun _ => R_ne

/-- nt.modforms.j: the function qj is holomorphic in the disc |q| < 1. -/
lemma Js_eq (z : ℍ) : Js (𝕢 z) = 𝕢 z * j z := by
  have hq : 𝕢 (z : ℂ) ≠ 0 := qParam_ne_zero _
  have hr := R_ne (q_mem z)
  rw [Js, cusp_eq, j, ← D_eq, R_mul]
  field_simp

lemma E_zero : cuspFunction 1 E₄ 0 = 1 := by
  have h : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero (by decide) (by decide)
  simpa [qExpansion_coeff] using h

/-- nt.modforms.j: j = 1/q + 744 + ⋯ -/
lemma Js_start : Js 0 = 1 ∧ deriv Js 0 = 744 := by
  have h1 : deriv (cuspFunction 1 E₄) 0 = 240 := by
    have h := E₄_qExpansion_coeff_one
    rw [qExpansion_coeff] at h
    simpa using h
  refine ⟨by rw [Js, E_zero, R_zero]; norm_num, ?_⟩
  have a := (analytic (cusp_diff E₄) zero_mem).differentiableAt.hasDerivAt
  have b := (analytic R_diff zero_mem).differentiableAt.hasDerivAt
  have h := ((a.fun_pow 3).fun_div b (R_ne zero_mem)).deriv
  rw [E_zero, R_zero, R_deriv, h1] at h
  refine (show deriv Js 0 = _ from h).trans (by norm_num)

/-- The function j is holomorphic on ℍ. -/
lemma j_holomorphic : MDiff j :=
  (E₄.holo'.pow 3).div CuspForm.discriminant.holo' discriminant_ne_zero

/-- qᴺF is holomorphic at q = 0: near q = 0 it is a function Φ(q) with Φ holomorphic at 0. -/
def PoleAtMost (N : ℕ) (F : ℍ → ℂ) : Prop :=
  ∃ Φ : ℂ → ℂ, AnalyticAt ℂ Φ 0 ∧ ∀ᶠ z : ℍ in atImInfty, 𝕢 (z : ℂ) ^ N * F z = Φ (𝕢 z)

lemma q_tendsto : Tendsto (fun z : ℍ => 𝕢 z) atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos

/-- An invariant holomorphic function with a limit at infinity is a form of weight zero,
so it is constant by nt.modforms.structure. -/
lemma constant (F : ℍ → ℂ) (hF : MDiff F) (hi : ∀ (γ : SL(2, ℤ)) z, F (γ • z) = F z) (c : ℂ)
    (hc : Tendsto F atImInfty (𝓝 c)) : ∀ z, F z = c := by
  have hs (γ : SL(2, ℤ)) : F ∣[(0 : ℤ)] γ = F := by
    funext z
    rw [SL_slash_apply, hi]
    simp
  let g : ModularForm 𝒮ℒ 0 :=
    { toFun := F
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hs γ
      holo' := hF
      bdd_at_cusps' := by
        intro a ha
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at ha
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z ha]
        intro γ _
        rw [hs γ]
        exact hc.isBigO_one ℝ }
  have h (z : ℍ) : F z = (qExpansion 1 g).coeff 0 := Structure.weightZero g z
  have : (qExpansion 1 g).coeff 0 = c := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun z => (h z).symm) hc
  exact fun z => (h z).trans this

/-- nt.modforms.j.proof, step 3: part (b). Subtract a multiple of jᴺ, so that the order of
the pole becomes smaller, and so on. -/
theorem polynomial (N : ℕ) (F : ℍ → ℂ) (hF : MDiff F)
    (hi : ∀ (γ : SL(2, ℤ)) z, F (γ • z) = F z) (hp : PoleAtMost N F) :
    ∃ P : ℂ[X], P.natDegree ≤ N ∧ ∀ z, F z = P.eval (j z) := by
  induction N generalizing F with
  | zero =>
    obtain ⟨Φ, hΦ, he⟩ := hp
    have hc : Tendsto F atImInfty (𝓝 (Φ 0)) := by
      refine (hΦ.continuousAt.tendsto.comp q_tendsto).congr' ?_
      filter_upwards [he] with z hz
      simpa using hz.symm
    exact ⟨C (Φ 0), by simp, fun z => by simp [constant F hF hi _ hc z]⟩
  | succ N ih =>
    obtain ⟨Φ, hΦ, he⟩ := hp
    let a := Φ 0
    let G : ℍ → ℂ := fun z => F z - a * j z ^ (N + 1)
    let Ψ : ℂ → ℂ := fun q => Φ q - a * Js q ^ (N + 1)
    have hΨ : AnalyticAt ℂ Ψ 0 :=
      hΦ.sub (analyticAt_const.mul ((analytic Js_diff zero_mem).pow _))
    have hΨ0 : Ψ 0 = 0 := by simp [Ψ, a, Js_start.1]
    have hG : MDiff G := by
      have h1 := UpperHalfPlane.mdifferentiable_iff.mp hF
      have h2 := UpperHalfPlane.mdifferentiable_iff.mp j_holomorphic
      exact UpperHalfPlane.mdifferentiable_iff.mpr (h1.sub ((h2.pow (N + 1)).const_mul a))
    obtain ⟨P, hP, hev⟩ := ih G hG (fun γ z => by simp only [G, hi, invariant]) (by
      refine ⟨dslope Ψ 0, hΨ.dslope 0, ?_⟩
      filter_upwards [he] with z hz
      have hq : 𝕢 (z : ℂ) ≠ 0 := qParam_ne_zero _
      apply mul_left_cancel₀ hq
      have hs := sub_smul_dslope Ψ 0 (𝕢 z)
      rw [hΨ0, sub_zero, sub_zero, smul_eq_mul] at hs
      rw [hs]
      simp only [Ψ, G, Js_eq, ← hz]
      ring)
    refine ⟨C a * X ^ (N + 1) + P, ?_, fun z => ?_⟩
    · exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _) (by omega)
    · have := hev z
      simp only [G] at this
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, ← this]
      ring

end Arche.Lessons.ModularForms.JPolynomial

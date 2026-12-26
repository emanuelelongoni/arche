import Arche.Lessons.Astra.AnaFlux1.Mass
import Arche.Lessons.Astra.AnaFlux1.Flux
import Arche.Lessons.Astra.AnaFlux1.Shared
namespace Arche.Lessons.Astra.AnaFlux1.Shell
open Shared Real Set Filter Topology InnerProductSpace Arche.Lessons.Forms.Divergence
open scoped RealInnerProductSpace
noncomputable section
variable {ρ : ℝ → ℝ}

def err (ρ : ℝ → ℝ) (x : Space) := 4*π*ρ ‖x‖ - 3*coeff ρ ‖x‖
def correction (ρ : ℝ → ℝ) (x : Space) :=
  (err ρ x / ‖x‖^2) • rankOne ℝ x x
def jac (ρ : ℝ → ℝ) (x : Space) :=
  coeff ρ ‖x‖ • ContinuousLinearMap.id ℝ Space + correction ρ x

lemma err0 : err ρ 0 = 0 := by simp [err, coeff]; ring

lemma continuous_norm_comp {f : ℝ → ℝ} (h : ContinuousOn f (Ici 0)) :
    Continuous (fun x : Space => f ‖x‖) :=
  h.comp_continuous continuous_norm (fun _ => norm_nonneg _)

set_option maxHeartbeats 800000 in
lemma regular (hc : ContinuousOn ρ (Ici 0)) (hd : ContinuousOn (coeff ρ) (Ici 0)) :
    Continuous (jac ρ) := by
  have c := continuous_norm_comp hd
  have e : Continuous (err ρ) :=
    (continuous_const.mul (continuous_norm_comp hc)).sub (continuous_const.mul c)
  apply Continuous.add (c.smul continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    rw [ContinuousAt,show correction ρ 0 = 0 by simp [correction]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have eq (z : Space) : ‖correction ρ z‖ = |err ρ z| := by
      by_cases hz : z = 0
      · simp [hz,err0,correction]
      rw [correction,norm_smul,norm_rankOne,Real.norm_eq_abs,abs_div,abs_of_nonneg
        (sq_nonneg ‖z‖),← sq,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]
    simp_rw [eq]
    have g := e.abs.tendsto (0 : Space)
    rw [err0,abs_zero] at g
    exact g
  · refine ContinuousAt.smul (f := fun z : Space => err ρ z / ‖z‖^2) (g := fun z => rankOne ℝ z z) ?_ ?_
    · exact e.continuousAt.div (continuous_norm.pow 2).continuousAt
        (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
    · exact ((rankOne ℝ (E := Space) (F := Space)).continuous.clm_apply continuous_id).continuousAt

lemma derivative (hd : ContinuousOn (coeff ρ) (Ici 0))
    (hp : ∀ r : ℝ, 0 < r → HasDerivAt (coeff ρ) ((4*π*ρ r - 3*coeff ρ r)/r) r)
    (x : Space) : HasFDerivAt (field ρ) (jac ρ x) x := by
  by_cases h : x = 0
  · subst x
    rw [hasFDerivAt_iff_tendsto]
    have c := continuous_norm_comp hd
    have eq (z : Space) :
        ‖z - 0‖⁻¹ * ‖field ρ z - field ρ 0 - jac ρ 0 (z-0)‖ =
          |coeff ρ ‖z‖ - coeff ρ 0| := by
      by_cases hz : z = 0
      · simp [hz]
      simp [field,jac,correction,← sub_smul,norm_smul]
      field_simp
    simp_rw [eq]
    simpa using ((c.sub (continuous_const (y := coeff ρ 0))).abs.tendsto (0 : Space))
  have hn := norm_pos_iff.mpr h
  have d : HasFDerivAt (fun z : Space => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have g := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at g
    convert g using 1
    ext v
    simp
    field_simp
  have k := ((hp ‖x‖ hn).comp_hasFDerivAt x d).smul (hasFDerivAt_id x)
  convert k using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  simp [jac, correction, err, smul_smul]
  ring_nf

lemma trace (x : Space) :
    (∑ i, ⟪jac ρ x (b 3 i), b 3 i⟫) = 4*π*ρ ‖x‖ := by
  have e (i : Fin 3) : ⟪jac ρ x (b 3 i), b 3 i⟫ =
      coeff ρ ‖x‖ + (err ρ x / ‖x‖^2) * ⟪x,b 3 i⟫^2 := by
    simp [jac,correction,inner_add_left,real_inner_smul_left,sq]
  simp_rw [e]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,(b 3).sum_sq_inner_left]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  by_cases h : x = 0
  · simp [h,coeff]; ring
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h)),err]
  ring

def Solves (ρ : ℝ → ℝ) (F : Space → Space) :=
  ContDiff ℝ 1 F ∧ Radial F ∧ ∀ x, divergence F x = 4*π*ρ ‖x‖

theorem shell (hc : ContinuousOn ρ (Ici 0)) :
    (∃! F, Solves ρ F) ∧
    (∀ F, Solves ρ F ↔ F = field ρ) ∧
    (∀ x, HasFDerivAt (field ρ) (jac ρ x) x) ∧ Continuous (jac ρ) ∧
    field ρ 0 = 0 ∧
    (∀ x : Space, x ≠ 0 → field ρ x = (mass ρ ‖x‖ / ‖x‖^2) • (‖x‖⁻¹ • x)) ∧
    (∀ R : ℝ, (∀ s, 0 ≤ s → s < R → ρ s = 0) → ∀ x : Space, ‖x‖ < R → field ρ x = 0) ∧
    (∀ R : ℝ, 0 ≤ R → (∀ s, R < s → ρ s = 0) → ∀ x : Space, R ≤ ‖x‖ →
      field ρ x = (mass ρ R / ‖x‖^2) • (‖x‖⁻¹ • x)) := by
  have hd := derivative (Mass.cont hc) (fun _ => Mass.diff hc)
  have hj := regular hc (Mass.cont hc)
  have eq : fderiv ℝ (field ρ) = jac ρ := funext fun x => (hd x).fderiv
  have form (x : Space) (hx : x ≠ 0) :
      field ρ x = (mass ρ ‖x‖ / ‖x‖^2) • (‖x‖⁻¹ • x) := by
    rw [field,coeff,ite_eq_right (norm_ne_zero_iff.mpr hx),smul_smul]
    congr 1
    ring
  have sol : Solves ρ (field ρ) := by
    refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hd x).differentiableAt,eq.symm ▸ hj⟩,
      ⟨fun r => mass ρ r / r^2,form⟩,fun x => ?_⟩
    rw [divergence,eq]
    exact trace x
  have uniq (F) (h : Solves ρ F) : F = field ρ :=
    Flux.unique h.1 sol.1 h.2.1 sol.2.1 fun x => (h.2.2 x).trans (sol.2.2 x).symm
  refine ⟨⟨field ρ,sol,uniq⟩,fun F => ⟨uniq F,fun e => e.symm ▸ sol⟩,hd,hj,
    by simp [field],form,?_,?_⟩
  · intro R hz x hx
    by_cases he : x = 0
    · simp [he,field]
    rw [form x he,Mass.zero hz (norm_nonneg _) hx]
    simp
  · intro R hr hz x hx
    by_cases he : x = 0
    · simp [he,field]
    rw [form x he,Mass.outside hc hz hr hx]

end
end Arche.Lessons.Astra.AnaFlux1.Shell


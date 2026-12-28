import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault1.General

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] (A : E ≃L[ℝ] E)

def stretches : Set ℝ := {r | ∃ v, ‖v‖ = 1 ∧ ‖A v‖ = r}
noncomputable def condition := sSup (stretches A) / sInf (stretches A)

lemma greatest : IsGreatest (stretches A) ‖(A : E →L[ℝ] E)‖ := by
  obtain ⟨x,hx,maximal⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) A.continuous.norm.continuousOn
  have bound (v : E) (hv : ‖v‖ = 1) : ‖A v‖ ≤ ‖(A : E →L[ℝ] E)‖ := by
    simpa [hv] using (A : E →L[ℝ] E).le_opNorm v
  refine ⟨⟨x,mem_sphere_zero_iff_norm.mp hx,le_antisymm
    (bound x (mem_sphere_zero_iff_norm.mp hx)) ?_⟩,?_⟩
  · exact ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun v hv =>
      maximal (mem_sphere_zero_iff_norm.mpr hv)
  · rintro _ ⟨v,hv,rfl⟩
    exact bound v hv

lemma least : IsLeast (stretches A) (1 / ‖(A.symm : E →L[ℝ] E)‖) := by
  have hp := A.norm_symm_pos
  constructor
  · obtain ⟨v,hv,he⟩ := (greatest A.symm).1
    refine ⟨‖(A.symm : E →L[ℝ] E)‖⁻¹ • A.symm v,?_,?_⟩
    · rw [norm_smul,he,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    · rw [map_smul,A.apply_symm_apply,norm_smul,hv,mul_one,
        Real.norm_of_nonneg (by positivity),one_div]
  · rintro _ ⟨v,hv,rfl⟩
    rw [div_le_iff₀ hp,mul_comm]
    simpa [hv] using (A.symm : E →L[ℝ] E).le_opNorm (A v)

theorem m2 :
    IsGreatest (stretches A) ‖(A : E →L[ℝ] E)‖ ∧
    IsLeast (stretches A) (1 / ‖(A.symm : E →L[ℝ] E)‖) ∧
    condition A = ‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖ ∧ 1 ≤ condition A := by
  have e : condition A = ‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖ := by
    rw [condition,(greatest A).csSup_eq,(least A).csInf_eq,one_div,div_inv_eq_mul]
  exact ⟨greatest A,least A,e,e.symm ▸ A.one_le_norm_mul_norm_symm⟩

theorem m3 :
    (∀ x y b e, A x = b → b ≠ 0 → A y = b+e →
      (‖e‖ / ‖b‖) / condition A ≤ ‖y-x‖ / ‖x‖) ∧
    ∃ x y b e, A x = b ∧ b ≠ 0 ∧ A y = b+e ∧ e ≠ 0 ∧
      ‖y-x‖ / ‖x‖ = (‖e‖ / ‖b‖) / condition A := by
  have u := A.norm_pos
  have l := A.norm_symm_pos
  rw [(m2 A).2.2.1]
  constructor
  · intro x y b e ax hb ay
    have ub : ‖e‖ ≤ ‖(A : E →L[ℝ] E)‖ * ‖y-x‖ := by
      simpa [map_sub,ay,ax] using (A : E →L[ℝ] E).le_opNorm (y-x)
    have lb : ‖x‖ ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖b‖ := by
      simpa [← ax] using (A.symm : E →L[ℝ] E).le_opNorm b
    have bx := norm_pos_iff.mpr hb
    have xx : 0 < ‖x‖ := norm_pos_iff.mpr fun hx => hb (by rw [← ax,hx,map_zero])
    field_simp
    nlinarith only [mul_le_mul ub lb xx.le (by positivity)]
  · obtain ⟨x,hx,ax⟩ := (least A).1
    obtain ⟨d,hd,ad⟩ := (greatest A).1
    refine ⟨x,x+d,A x,A d,rfl,norm_pos_iff.mp (by rw [ax]; positivity),
      map_add _ _ _,norm_pos_iff.mp (by rw [ad]; exact u),?_⟩
    rw [add_sub_cancel_left,hx,hd,ax,ad]
    field_simp

theorem m6 (c : ℝ) (hc : c ≠ 0) :
    ∃ B : E ≃L[ℝ] E, (∀ v, B v = c • A v) ∧ condition B = condition A := by
  let B : E ≃L[ℝ] E := {
    toFun := fun v => c • A v
    invFun := fun v => c⁻¹ • A.symm v
    map_add' := by intros; simp [smul_add]
    map_smul' := by intros; simp [smul_comm c]
    left_inv := by intro v; simp [inv_smul_smul₀ hc]
    right_inv := by intro v; simp [smul_inv_smul₀ hc] }
  have e : (B : E →L[ℝ] E) = c • (A : E →L[ℝ] E) := by ext; rfl
  have i : (B.symm : E →L[ℝ] E) = c⁻¹ • (A.symm : E →L[ℝ] E) := by ext; rfl
  refine ⟨B,fun _ => rfl,?_⟩
  rw [(m2 B).2.2.1,(m2 A).2.2.1,e,i,norm_smul,norm_smul,norm_inv]
  have hn := norm_ne_zero_iff.mpr hc
  field_simp

end Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault1.General

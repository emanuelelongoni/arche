import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Logistic

open scoped RealInnerProductSpace
open Metric Set

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def L (z : ι → E) (b : E) : ℝ := -∑ i, Real.log (1 + Real.exp (-⟪z i,b⟫))

def Separates (z : ι → E) (b : E) : Prop :=
  (∀ i, 0 ≤ ⟪z i,b⟫) ∧ ∃ i, 0 < ⟪z i,b⟫

private noncomputable def cost (x : ι → ℝ) := ∑ i, Real.log (1 + Real.exp (-x i))
private noncomputable def penalty (x : ι → ℝ) := ∑ i, max (-x i) 0

private lemma lower (x : ι → ℝ) : penalty x ≤ cost x := by
  apply Finset.sum_le_sum
  intro i _
  apply max_le
  · exact (Real.log_exp (-x i)).symm.le.trans (Real.log_le_log (Real.exp_pos (-x i)) (by linarith))
  · exact Real.log_nonneg (by linarith [Real.exp_pos (-x i)])

/-- Work on the image space of the scores to remove flat directions. -/
private lemma min_cost (R : Submodule ℝ (ι → ℝ))
    (h : ∀ x ∈ R, x ≠ 0 → ∃ i, x i < 0) :
    ∃ x ∈ R, ∀ y ∈ R, cost x ≤ cost y := by
  have hf : Continuous (cost (ι := ι)) := by
    unfold cost
    apply continuous_finsetSum
    intro i _
    exact Continuous.log (by fun_prop) (fun _ => by positivity)
  have hg : Continuous (penalty (ι := ι)) := by unfold penalty; fun_prop
  have hcl := R.isClosed_of_finiteDimensional
  let S := sphere (0 : ι → ℝ) 1 ∩ (R : Set (ι → ℝ))
  have hs (x : ι → ℝ) (hx : x ∈ R) (hn : x ≠ 0) : ‖x‖⁻¹ • x ∈ S := by
    refine ⟨?_, R.smul_mem _ hx⟩
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm hn
  by_cases he : S.Nonempty
  · obtain ⟨w,hw,hwmin⟩ := ((isCompact_sphere _ _).inter_right hcl).exists_isMinOn he hg.continuousOn
    have hp : 0 < penalty w := by
      obtain ⟨i,hi⟩ := h w hw.2 (by
        have := hw.1
        simp only [mem_sphere,dist_zero_right] at this
        intro hz; simp [hz] at this)
      exact Finset.sum_pos' (fun j _ => le_max_right _ _)
        ⟨i,Finset.mem_univ _,lt_of_lt_of_le (neg_pos.mpr hi) (le_max_left _ _)⟩
    let r := cost (0 : ι → ℝ) / penalty w
    have h0 : 0 ≤ cost (0 : ι → ℝ) :=
      le_trans (Finset.sum_nonneg fun _ _ => le_max_right _ _) (lower _)
    have hr : 0 ≤ r := div_nonneg h0 hp.le
    have hmem : (0 : ι → ℝ) ∈ closedBall 0 r ∩ (R : Set (ι → ℝ)) :=
      ⟨mem_closedBall_self hr, R.zero_mem⟩
    obtain ⟨x,hx,hmin⟩ := ((isCompact_closedBall _ _).inter_right hcl).exists_isMinOn
      ⟨_,hmem⟩ hf.continuousOn
    refine ⟨x,hx.2, fun y hy => ?_⟩
    by_cases hball : y ∈ closedBall 0 r
    · exact hmin ⟨hball,hy⟩
    rw [mem_closedBall,dist_zero_right,not_le] at hball
    have hny := hr.trans_lt hball
    have hpen : penalty w ≤ ‖y‖⁻¹ * penalty y := by
      apply (hwmin (hs y hy (norm_pos_iff.mp hny))).trans
      unfold penalty
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Pi.smul_apply, smul_eq_mul, ← mul_neg, mul_max_of_nonneg _ _ (by positivity), mul_zero]
    rw [inv_mul_eq_div, le_div_iff₀ hny] at hpen
    have hlt := (div_lt_iff₀ hp).mp hball
    exact (hmin hmem).trans (le_trans (by linarith : cost (0 : ι → ℝ) ≤ penalty y) (lower y))
  · refine ⟨0,R.zero_mem,fun y hy => ?_⟩
    have : y = 0 := Classical.byContradiction fun hn => he ⟨_,hs y hy hn⟩
    rw [this]

private lemma max_of_no_sep (z : ι → E) (hn : ¬ ∃ b, Separates z b) :
    ∃ b, ∀ c, L z c ≤ L z b := by
  let F : E →ₗ[ℝ] (ι → ℝ) := {
    toFun b i := ⟪z i,b⟫
    map_add' := by intro a b; ext i; exact inner_add_right _ _ _
    map_smul' := by intro t b; ext i; exact real_inner_smul_right _ _ _ }
  have h (x : ι → ℝ) (hx : x ∈ F.range) (hne : x ≠ 0) : ∃ i, x i < 0 := by
    obtain ⟨b,rfl⟩ := hx
    by_contra! ha
    apply hn
    refine ⟨b,ha,?_⟩
    by_contra! hb
    exact hne (funext fun i => le_antisymm (hb i) (ha i))
  obtain ⟨x,⟨b,rfl⟩,hb⟩ := min_cost F.range h
  exact ⟨b,fun c => neg_le_neg (hb (F c) ⟨c,rfl⟩)⟩

/-- Differentiate along a line at a maximum. -/
private lemma weights (z : ι → E) (b : E) (hb : ∀ c, L z c ≤ L z b) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • z i = 0 := by
  let c (i : ι) := Real.exp (-⟪z i,b⟫) / (1 + Real.exp (-⟪z i,b⟫))
  refine ⟨c,fun i => by unfold c; positivity,?_⟩
  have hd (w : E) : ⟪∑ i, c i • z i,w⟫ = 0 := by
    let a (i : ι) (t : ℝ) := Real.log (1 + Real.exp (-(⟪z i,b⟫ + t * ⟪z i,w⟫)))
    have hi (i : ι) : HasDerivAt (a i) (-(c i * ⟪z i,w⟫)) 0 := by
      have h := (((((hasDerivAt_id' (0:ℝ)).mul_const ⟪z i,w⟫).const_add
        ⟪z i,b⟫).neg.exp.const_add 1).log (by norm_num; positivity)
      convert h using 1
      simp [c]
      ring
    have hs : HasDerivAt (fun t => ∑ i, a i t) (∑ i, -(c i * ⟪z i,w⟫)) 0 :=
      HasDerivAt.fun_sum (fun i _ => hi i)
    have he (t : ℝ) : ∑ i, a i t = -L z (b + t • w) := by
      simp [a,L,inner_add_right,real_inner_smul_right]
    have hl : IsLocalMin (fun t => ∑ i, a i t) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      change (∑ i, a i 0) ≤ ∑ i, a i t
      rw [he,he,zero_smul,add_zero]
      exact neg_le_neg (hb _)
    have hh := hs.deriv.symm.trans hl.deriv_eq_zero
    simpa [sum_inner, real_inner_smul_left] using hh
  exact inner_self_eq_zero.mp (hd _)

private lemma exclusive (z : ι → E) (h : ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • z i = 0) :
    ¬ ∃ b, Separates z b := by
  obtain ⟨c,hc,he⟩ := h
  rintro ⟨b,hb,i,hi⟩
  have hpos : 0 < ⟪∑ j, c j • z j,b⟫ := by
    simp only [sum_inner, real_inner_smul_left]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hc j).le (hb j))
      ⟨i,Finset.mem_univ _,mul_pos (hc i) hi⟩
  simp [he] at hpos

theorem criterion (z : ι → E) : (∃ b, ∀ c, L z c ≤ L z b) ↔ ¬ ∃ b, Separates z b :=
  ⟨fun ⟨b,h⟩ => exclusive z (weights z b h), max_of_no_sep z⟩

theorem stiemke (z : ι → E) :
    (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • z i = 0) ↔ ¬ ∃ b, Separates z b := by
  refine ⟨exclusive z, fun h => ?_⟩
  obtain ⟨b,hb⟩ := (criterion z).mpr h
  exact weights z b hb

end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Logistic

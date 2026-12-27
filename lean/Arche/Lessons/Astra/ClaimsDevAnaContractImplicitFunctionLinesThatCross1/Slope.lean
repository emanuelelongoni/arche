import Mathlib

open Topology Filter
namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Slope

lemma along {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {D : E →L[ℝ] ℝ} {γ : ℝ → E} {a : ℝ} {g : ℝ → ℝ}
    (d : HasFDerivAt F D (γ a)) (c : ContinuousAt γ a)
    (zero : ∀ᶠ x in 𝓝 a, F (γ x) = 0)
    (e v : E) (he : ‖e‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hne : D v ≠ 0)
    (path : ∀ x, γ x - γ a = (x-a) • e + (g x-g a) • v) :
    HasDerivAt g (-D e / D v) a := by
  let p := D e
  let q := D v
  have qpos : 0 < |q| := abs_pos.mpr hne
  have err (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ x in 𝓝 a, |p*(x-a) + q*(g x-g a)| ≤ ε * (|x-a| + |g x-g a|) := by
    filter_upwards [zero, c.tendsto.eventually ((hasFDerivAt_iff_isLittleO.mp d).def hε)] with x z h
    rw [z, zero.self_of_nhds, sub_zero, zero_sub, norm_neg, path, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs] at h
    rw [mul_comm p,mul_comm q]
    refine h.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hε.le)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) he)
      (mul_le_of_le_one_right (abs_nonneg _) hv)
  let M := 2*|p|/|q| + 1
  have bound : ∀ᶠ x in 𝓝 a, |g x-g a| ≤ M*|x-a| := by
    filter_upwards [err _ (half_pos qpos)] with x hx
    have h := abs_sub (p*(x-a)+q*(g x-g a)) (p*(x-a))
    rw [add_sub_cancel_left, abs_mul, abs_mul] at h
    apply le_of_mul_le_mul_left _ qpos
    rw [show |q| *(M*|x-a|) = (2*|p|+|q|)*|x-a| by unfold M; field_simp; ring]
    linarith
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have mp : 0 < 1+M := by unfold M; positivity
  filter_upwards [bound, err (ε*|q|/(1+M)) (by positivity)] with x hb hx
  rw [smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ qpos
  change |q| * |g x - g a - (x-a)*(-p/q)| ≤ _
  rw [← abs_mul, show q*(g x-g a-(x-a)*(-p/q)) = p*(x-a)+q*(g x-g a) by
    have : q ≠ 0 := hne
    field_simp
    ring]
  refine hx.trans ?_
  calc
    _ ≤ ε*|q|/(1+M) * (|x-a| + M*|x-a|) := by gcongr
    _ = _ := by field_simp; ring

theorem certificate {F : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (d : HasFDerivAt F D (a,b)) (hne : D (0,1) ≠ 0)
    (c : ContinuousAt g a) (ga : g a = b) (z : ∀ᶠ x in 𝓝 a, F (x,g x) = 0) :
    HasDerivAt g (-D (1,0) / D (0,1)) a := by
  subst b
  exact along (γ := fun x => (x,g x)) d (continuousAt_id.prodMk_nhds c) z
    (1,0) (0,1) (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hne
    (by intro x; ext <;> simp)

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Slope

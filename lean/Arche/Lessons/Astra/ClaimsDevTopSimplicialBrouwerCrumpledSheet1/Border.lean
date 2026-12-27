import Arche.Lessons.Astra.TopSimplicialHomology1.Antipode

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet1.Border

open Metric TopSimplicialHomology1.Antipode
open scoped RealInnerProductSpace

private lemma root {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    let t := (Real.sqrt (b^2 + a*d) - b) / a
    0 < t ∧ a*t^2 + 2*b*t = d ∧ ∀ s : ℝ, 0 < s → a*s^2 + 2*b*s = d → t = s := by
  intro t
  have hs := Real.sq_sqrt (show 0 ≤ b^2 + a*d by positivity)
  have hb : b < Real.sqrt (b^2 + a*d) := by
    nlinarith [Real.sqrt_nonneg (b^2 + a*d),mul_pos ha hd]
  have ht : 0 < t := div_pos (sub_pos.mpr hb) ha
  have h : a*t^2 + 2*b*t = d := by
    unfold t
    field_simp
    nlinarith
  refine ⟨ht,h,fun s hsp he => ?_⟩
  have e : (t-s)*(a*t*s+d) = 0 := by linear_combination s*h - t*he
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))

theorem certificate (n : ℕ) (hn : 1 ≤ n) (g : closedBall (0 : E n) 1 → E n)
    (hg : Continuous g) (fix : ∀ x, ‖x.val‖ = 1 → g x = x.val)
    (y : E n) (hy : ‖y‖ < 1) : ∃ x, g x = y := by
  by_contra! miss
  let v := fun x => g x - y
  let a := fun x => ‖v x‖ ^ 2
  let b := fun x => ⟪y, v x⟫
  let d := 1 - ‖y‖ ^ 2
  have ha (x) : 0 < a x := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (miss x))) _
  have hd : 0 < d := by unfold d; nlinarith [norm_nonneg y]
  let t := fun x => (Real.sqrt (b x ^ 2 + a x * d) - b x) / a x
  have cv : Continuous v := hg.sub continuous_const
  have ca : Continuous a := cv.norm.pow 2
  have cb : Continuous b := continuous_const.inner cv
  have ct : Continuous t :=
    ((((cb.pow 2).add (ca.mul continuous_const)).sqrt).sub cb).div ca (fun x => (ha x).ne')
  let r := fun x => y + t x • v x
  have cr : Continuous r := continuous_const.add (ct.smul cv)
  have ray (x) (s : ℝ) : ‖y + s • v x‖ = 1 ↔ a x*s^2 + 2*b x*s = d := by
    have eq := norm_add_sq_real y (s • v x)
    rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at eq
    unfold a b d
    constructor
    · intro e
      rw [e] at eq
      nlinarith
    · intro h
      nlinarith [norm_nonneg (y+s • v x)]
  have lands (x) : r x ∈ sphere (0 : E n) 1 :=
    mem_sphere_zero_iff_norm.mpr ((ray x (t x)).mpr (root (b := b x) (ha x) hd).2.1)
  apply TopSimplicialHomology1.Antipode.certificate n hn
  refine ⟨fun x => ⟨r x,lands x⟩,cr.subtype_mk lands,?_⟩
  intro x hx
  have h := mem_sphere_zero_iff_norm.mp hx
  have one : y + (1 : ℝ) • v x = x.val := by simp [v,fix x h]
  have e : t x = 1 := (root (b := b x) (ha x) hd).2.2 1 one_pos
    ((ray x 1).mp (by rw [one,h]))
  change y + t x • v x = x.val
  rwa [e]

end Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet1.Border

import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Curves
open Shared Real

variable {l h r s : ℝ}

def swap (l h r s : ℝ) : ↥(Model l h r s) ≃ₜ ↥(Model r s l h) where
  toFun p := ⟨(p.val.1,p.val.2.2,p.val.2.1), p.property.symm⟩
  invFun p := ⟨(p.val.1,p.val.2.2,p.val.2.1), p.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma unit (z : Circle) : z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, sq] using z.normSq_coe

private lemma make (x y : ℝ) (e : x^2+y^2 = 1) :
    ∃ z : Circle, z.val.re = x ∧ z.val.im = y := by
  refine ⟨⟨⟨x,y⟩, mem_sphere_zero_iff_norm.mpr ?_⟩, rfl, rfl⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
  simpa [sq] using e

private lemma interval {x t : ℝ} (v : l < h) (e : x^2 = (t-l)*(h-t)) : l ≤ t ∧ t ≤ h := by
  constructor
  · by_contra! hlt
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr (hlt.trans v))).not_ge
      (e ▸ sq_nonneg x)
  · by_contra! hlt
    exact (mul_neg_of_pos_of_neg (sub_pos.mpr (v.trans hlt)) (sub_neg.mpr hlt)).not_ge
      (e ▸ sq_nonneg x)

private lemma param {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (f : X → Y) (hf : Continuous f)
    (hi : Function.Injective f) (hs : Function.Surjective f) : Nonempty (Y ≃ₜ X) :=
  ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hs⟩) hf).symm⟩

private def sign (b : Bool) : ℝ := if b then 1 else -1

theorem nested (u : r < l) (v : l < h) (w : h < s) :
    Nonempty (↥(Model l h r s) ≃ₜ Circle × Bool) := by
  let T (z : Circle) := (l+h+(h-l)*z.val.re)/2
  let X (z : Circle) := (h-l)/2*z.val.im
  let Y (t : ℝ) := √((t-r)*(s-t))
  have xeq (z : Circle) : (X z)^2 = (T z-l)*(h-T z) := by
    unfold X T
    linear_combination ((h-l)^2/4) * unit z
  have pos (z : Circle) : 0 < (T z-r)*(s-T z) := by
    obtain ⟨h₁,h₂⟩ := interval v (xeq z)
    exact mul_pos (sub_pos.mpr (u.trans_le h₁)) (sub_pos.mpr (h₂.trans_lt w))
  let F : Circle × Bool → ↥(Model l h r s) := fun p =>
    ⟨(T p.1,X p.1,sign p.2*Y (T p.1)), xeq p.1, by
      change (sign p.2*Y (T p.1))^2 = _
      rw [mul_pow, show (sign p.2)^2 = 1 by unfold sign; split <;> norm_num, one_mul]
      exact Real.sq_sqrt (pos _).le⟩
  apply param F
  · have cs : Continuous sign := continuous_of_discreteTopology
    unfold F T X Y
    fun_prop
  · rintro ⟨z,b⟩ ⟨z',b'⟩ e
    have e' : (T z, X z, sign b*Y (T z)) = (T z', X z', sign b'*Y (T z')) :=
      congrArg Subtype.val e
    simp only [Prod.mk.injEq] at e'
    obtain ⟨et,ex,ey⟩ := e'
    have hz : z = z' := by
      apply Circle.ext
      apply Complex.ext
      · apply mul_left_cancel₀ (sub_ne_zero.mpr v.ne')
        unfold T at et
        linarith
      · exact mul_left_cancel₀ (by linarith : (h-l)/2 ≠ 0) ex
    subst z'
    have sy := mul_right_cancel₀ (Real.sqrt_pos.mpr (pos z)).ne' ey
    cases b <;> cases b' <;> first | rfl | norm_num [sign] at sy
  · rintro ⟨⟨t,x,y⟩,hx,hy⟩
    change x^2 = (t-l)*(h-t) at hx
    change y^2 = (t-r)*(s-t) at hy
    obtain ⟨z,hz,hz'⟩ := make ((2*t-l-h)/(h-l)) (2*x/(h-l)) (by
      have := sub_pos.mpr v
      field_simp
      linear_combination 4 * hx)
    have et : T z = t := by unfold T; rw [hz, mul_div_cancel₀ _ (sub_ne_zero.mpr v.ne')]; ring
    have ex : X z = x := by unfold X; rw [hz']; have := sub_pos.mpr v; field_simp
    have sy : Y t = |y| := by unfold Y; rw [← hy, sqrt_sq_eq_abs]
    rcases le_total 0 y with hpos|hneg
    · refine ⟨(z,true), Subtype.ext ?_⟩
      change (T z,X z,sign true*Y (T z)) = (t,x,y)
      simp [sign, et, ex, sy, abs_of_nonneg hpos]
    · refine ⟨(z,false), Subtype.ext ?_⟩
      change (T z,X z,sign false*Y (T z)) = (t,x,y)
      simp [sign, et, ex, sy, abs_of_nonpos hneg]

theorem partialOverlap (u : l < r) (v : r < h) (w : h < s) :
    Nonempty (↥(Model l h r s) ≃ₜ Circle) := by
  let T (z : Circle) := r+(h-r)*z.val.im^2
  let X (t : ℝ) := √((t-l)*(h-r))
  let Y (t : ℝ) := √((s-t)*(h-r))
  have p := sub_pos.mpr v
  have xpos (t : ℝ) (ht : r ≤ t) := mul_pos (sub_pos.mpr (u.trans_le ht)) p
  have ypos (t : ℝ) (ht : t ≤ h) := mul_pos (sub_pos.mpr (ht.trans_lt w)) p
  have hor (z : Circle) : h-T z = (h-r)*z.val.re^2 := by
    unfold T
    linear_combination -(h-r) * unit z
  have ver (z : Circle) : T z-r = (h-r)*z.val.im^2 := by unfold T; ring
  have lo (z : Circle) : r ≤ T z :=
    sub_nonneg.mp ((ver z).symm ▸ mul_nonneg p.le (sq_nonneg _))
  have hi (z : Circle) : T z ≤ h :=
    sub_nonneg.mp ((hor z).symm ▸ mul_nonneg p.le (sq_nonneg _))
  let F : Circle → ↥(Model l h r s) := fun z =>
    ⟨(T z,X (T z)*z.val.re,Y (T z)*z.val.im), by
      change (X (T z)*z.val.re)^2 = (T z-l)*(h-T z)
      unfold X
      rw [mul_pow, Real.sq_sqrt (xpos _ (lo z)).le, hor, mul_assoc], by
      change (Y (T z)*z.val.im)^2 = (T z-r)*(s-T z)
      unfold Y
      rw [mul_pow, Real.sq_sqrt (ypos _ (hi z)).le, ver]
      ring⟩
  apply param F
  · unfold F X Y T
    fun_prop
  · intro z z' e
    have e' : (T z,X (T z)*z.val.re,Y (T z)*z.val.im) =
        (T z',X (T z')*z'.val.re,Y (T z')*z'.val.im) := congrArg Subtype.val e
    simp only [Prod.mk.injEq] at e'
    obtain ⟨et,ex,ey⟩ := e'
    rw [← et] at ex ey
    exact Circle.ext (Complex.ext
      (mul_left_cancel₀ (Real.sqrt_pos.mpr (xpos _ (lo z))).ne' ex)
      (mul_left_cancel₀ (Real.sqrt_pos.mpr (ypos _ (hi z))).ne' ey))
  · rintro ⟨⟨t,x,y⟩,hx,hy⟩
    change x^2 = (t-l)*(h-t) at hx
    change y^2 = (t-r)*(s-t) at hy
    have ht := (interval (u.trans v) hx).2
    have ht' := (interval (v.trans w) hy).1
    have ex : (x / X t)^2 = (h-t)/(h-r) := by
      unfold X
      rw [div_pow, hx, Real.sq_sqrt (xpos _ ht').le]
      exact mul_div_mul_left _ _ (sub_ne_zero.mpr (u.trans_le ht').ne')
    have ey : (y / Y t)^2 = (t-r)/(h-r) := by
      unfold Y
      rw [div_pow, hy, Real.sq_sqrt (ypos _ ht).le, mul_comm (t-r)]
      exact mul_div_mul_left _ _ (sub_ne_zero.mpr (ht.trans_lt w).ne')
    obtain ⟨z,hz,hz'⟩ := make (x / X t) (y / Y t) (by
      rw [ex, ey, ← add_div, show h-t+(t-r) = h-r by ring, div_self p.ne'])
    have et : T z = t := by
      unfold T
      rw [hz', ey, mul_div_cancel₀ _ p.ne']
      ring
    refine ⟨z, Subtype.ext ?_⟩
    change (T z,X (T z)*z.val.re,Y (T z)*z.val.im) = (t,x,y)
    rw [et, hz, hz', mul_div_cancel₀ _ (Real.sqrt_pos.mpr (xpos _ ht')).ne',
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (ypos _ ht)).ne']

end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Curves

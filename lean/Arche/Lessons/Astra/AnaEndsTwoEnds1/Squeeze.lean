import Mathlib
namespace Arche.Lessons.Astra.AnaEndsTwoEnds1.Squeeze
open Set MeasureTheory Filter Topology
noncomputable section

structure Shape (a b : ℝ) (u d : ℝ → ℝ) : Prop where
  cu : ContinuousOn u (Icc a b)
  cd : ContinuousOn d (Icc a b)
  du : ∀ x ∈ Ioo a b, HasDerivAt u (d x) x
  left : u a = 0
  right : u b = 0

variable {a b l : ℝ} {p w u d v e L : ℝ → ℝ}

lemma parts (hab : a < b) (cp : ContinuousOn p (Icc a b)) (hu : Shape a b u d)
    (hv : Shape a b v e) (cl : ContinuousOn L (Icc a b))
    (flux : ∀ x ∈ Ioo a b, HasDerivAt (fun y => p y * e y) (-L x) x) :
    (∫ x in a..b, u x * L x) = ∫ x in a..b, d x * (p x * e x) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (show ContinuousOn u (uIcc a b) by rw [uIcc_of_le hab.le]; exact hu.cu)
    (show ContinuousOn (fun x => p x * e x) (uIcc a b) by rw [uIcc_of_le hab.le]; exact cp.mul hv.cd)
    (u' := d) (v' := fun x => -L x)
    (by rw [min_eq_left hab.le, max_eq_right hab.le]; exact hu.du)
    (by rw [min_eq_left hab.le, max_eq_right hab.le]; exact flux)
    (hu.cd.intervalIntegrable_of_Icc hab.le) (cl.neg.intervalIntegrable_of_Icc hab.le)
  simpa [hu.left, hu.right, intervalIntegral.integral_neg] using h

lemma regular (hab : a < b) (cp : ContinuousOn p (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < p x)
    (cw : ContinuousOn w (Icc a b)) (hu : Shape a b u d) (hv : Shape a b v e)
    (pv : ∀ x ∈ Ioo a b, 0 < v x) (cl : ContinuousOn L (Icc a b))
    (flux : ∀ x ∈ Ioo a b, HasDerivAt (fun y => p y * e y) (-L x) x)
    (sup : ∀ x ∈ Icc a b, l * w x * v x ≤ L x) (ε : ℝ) (he : 0 < ε) :
    (∫ x in a..b, l * (w x * u x^2) * v x / (v x + ε)) ≤ ∫ x in a..b, p x * d x^2 := by
  let F := fun x => u x^2 / (v x + ε)
  let D := fun x => (2 * u x * d x * (v x + ε) - u x^2 * e x) / (v x + ε)^2
  have pos (x) (hx : x ∈ Icc a b) : 0 < v x + ε := by
    rcases hx.1.eq_or_lt with h|h
    · rw [← h,hv.left,zero_add]; exact he
    rcases hx.2.eq_or_lt with k|k
    · rw [k,hv.right,zero_add]; exact he
    exact add_pos (pv _ ⟨h,k⟩) he
  have cv := hv.cu.add (continuousOn_const (c := ε))
  have hf : Shape a b F D := by
    refine ⟨(hu.cu.pow 2).div cv (fun x hx => (pos x hx).ne'), ?_, ?_,
      by simp [F,hu.left], by simp [F,hu.right]⟩
    · exact ((((continuousOn_const.mul hu.cu).mul hu.cd).mul cv).sub
        ((hu.cu.pow 2).mul hv.cd)).div (cv.pow 2) (fun x hx => pow_ne_zero 2 (pos x hx).ne')
    · intro x hx
      simpa [F,D] using! (((hu.du x hx).pow 2).div ((hv.du x hx).add_const ε)
        (pos x (Ioo_subset_Icc_self hx)).ne')
  have hk : ContinuousOn (fun x => l * (w x * u x^2) * v x / (v x + ε)) (Icc a b) :=
    ((continuousOn_const.mul (cw.mul (hu.cu.pow 2))).mul hv.cu).div cv (fun x hx => (pos x hx).ne')
  calc
    _ ≤ ∫ x in a..b, F x * L x := by
      apply intervalIntegral.integral_mono_on hab.le (hk.intervalIntegrable_of_Icc hab.le)
        ((hf.cu.mul cl).intervalIntegrable_of_Icc hab.le)
      intro x hx
      dsimp [F]
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (pos x hx).le
      linarith only [mul_le_mul_of_nonneg_left (sup x hx) (sq_nonneg (u x))]
    _ = _ := parts hab cp hf hv cl flux
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab.le
        ((hf.cd.mul (cp.mul hv.cd)).intervalIntegrable_of_Icc hab.le)
        ((cp.mul (hu.cd.pow 2)).intervalIntegrable_of_Icc hab.le)
      intro x hx
      dsimp [D]
      have h := pos x hx
      field_simp
      nlinarith only [mul_nonneg (hp x hx).le (sq_nonneg (d x * (v x + ε) - e x * u x))]

/-- The endpoints may be zeros of v. On the open interval the multipliers
converge to one from below and the absolute integrands are bounded by |f|. -/
lemma removeEps {a b : ℝ} (hab : a < b) (v f : ℝ → ℝ)
    (hv : ContinuousOn v (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hp : ∀ x ∈ Ioo a b, 0 < v x) (C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → (∫ x in a..b, f x * v x / (v x + ε)) ≤ C) :
    (∫ x in a..b, f x) ≤ C := by
  let F (ε x : ℝ) := f x * v x / (v x + ε)
  have t : Tendsto (fun ε => ∫ x in Ioo a b, F ε x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in Ioo a b, f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |f x|)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hc : ContinuousOn (F ε) (Ioo a b) :=
        ((hf.mul hv).mono Ioo_subset_Icc_self).div
          ((hv.add continuousOn_const).mono Ioo_subset_Icc_self)
          (fun x hx => (add_pos (hp x hx) hε).ne')
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have px := hp x hx
      have pe : 0 < ε := hε
      unfold F
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos px, abs_of_pos (add_pos px pe),
        div_le_iff₀ (add_pos px pe)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pe.le) (abs_nonneg _)
    · exact hf.abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have px := (hp x hx).ne'
      have lim : Tendsto (fun ε : ℝ => v x + ε) (𝓝[>] (0:ℝ)) (𝓝 (v x)) := by
        simpa using (tendsto_const_nhds (x := v x)).add
          (show Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa [F, mul_div_cancel_right₀ _ px] using!
        ((tendsto_const_nhds (x := f x * v x)).div lim px)
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  apply le_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa only [F, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] using h ε hε


lemma trial : (∫ x in (0:ℝ)..1, (x*(1-x))^2) = 1/30 ∧
    (∫ x in (0:ℝ)..1, (1/7+x)*(1-2*x)^2) = 3/14 := by
  constructor
  · have h (x : ℝ) : HasDerivAt (fun t => t^3/3 - t^4/2 + t^5/5) ((x*(1-x))^2) x := by
      convert! ((((hasDerivAt_id' x).pow 3).div_const 3).sub
        (((hasDerivAt_id' x).pow 4).div_const 2)).add
          (((hasDerivAt_id' x).pow 5).div_const 5) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  · have h (x : ℝ) : HasDerivAt (fun t => t/7 + 3*t^2/14 - 8*t^3/7 + t^4)
        ((1/7+x)*(1-2*x)^2) x := by
      convert! ((((hasDerivAt_id' x).div_const 7).add
        ((((hasDerivAt_id' x).pow 2).const_mul 3).div_const 14)).sub
          ((((hasDerivAt_id' x).pow 3).const_mul 8).div_const 7)).add
            ((hasDerivAt_id' x).pow 4) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num

open Set

/-- A positive test shape with a pointwise lower bound for its image under L.
Both signs follow by expanding in powers of x and 1 - x. -/
lemma super : ∃ v e L : ℝ → ℝ, Continuous v ∧ Continuous e ∧ Continuous L ∧
    (∀ x, HasDerivAt v (e x) x) ∧ v 0 = 0 ∧ v 1 = 0 ∧
    (∀ x ∈ Ioo (0:ℝ) 1, 0 < v x) ∧
    (∀ x, HasDerivAt (fun y => (1/7+y) * e y) (-L x) x) ∧
    (∀ x ∈ Icc (0:ℝ) 1, 3.1 * v x ≤ L x) := by
  let v := fun x : ℝ => 25*x^7 - 138*x^6 + 328*x^5 - 442*x^4 + 377*x^3 - 210*x^2 + 60*x
  let e := fun x : ℝ => 175*x^6 - 828*x^5 + 1640*x^4 - 1768*x^3 + 1131*x^2 - 420*x + 60
  let d := fun x : ℝ => 1050*x^5 - 4140*x^4 + 6560*x^3 - 5304*x^2 + 2262*x - 420
  let L := fun x : ℝ => -(e x + (1/7+x)*d x)
  have de (x : ℝ) : HasDerivAt e (d x) x := by
    have h := hasDerivAt_id' x
    unfold e d
    convert! (((((((h.pow 6).const_mul 175).sub ((h.pow 5).const_mul 828)).add
      ((h.pow 4).const_mul 1640)).sub ((h.pow 3).const_mul 1768)).add
        ((h.pow 2).const_mul 1131)).sub (h.const_mul 420)).add_const 60 using 1
    ring
  refine ⟨v, e, L, by unfold v; fun_prop, by unfold e; fun_prop, by unfold L e d; fun_prop,
    ?_, by norm_num [v], by norm_num [v], ?_, ?_, ?_⟩
  · intro x
    have h := hasDerivAt_id' x
    unfold v e
    convert! (((((((h.pow 7).const_mul 25).sub ((h.pow 6).const_mul 138)).add
      ((h.pow 5).const_mul 328)).sub ((h.pow 4).const_mul 442)).add
        ((h.pow 3).const_mul 377)).sub ((h.pow 2).const_mul 210)).add (h.const_mul 60) using 1
    ring
  · rintro x ⟨hx,hx'⟩
    have hy := sub_pos.mpr hx'
    rw [show v x = 60*x*(1-x)^6 + 150*x^2*(1-x)^5 + 227*x^3*(1-x)^4 +
        166*x^4*(1-x)^3 + 64*x^5*(1-x)^2 + 10*x^6*(1-x) by unfold v; ring]
    positivity
  · intro x
    exact (((hasDerivAt_id' x).const_add (1/7)).mul (de x)).congr_deriv (by simp [L])
  · rintro x ⟨hx,hx'⟩
    have hy := sub_nonneg.mpr hx'
    apply sub_nonneg.mp
    rw [show L x - 3.1 * v x = (23160*x*(1-x)^6 + 60*x^2*(1-x)^5 + 531*x^3*(1-x)^4 +
        28038*x^4*(1-x)^3 + 212*x^5*(1-x)^2 + 1290*x^6*(1-x) + 60*x^7)/70 by
          unfold L e d v
          ring]
    positivity


def Eigen (a b : ℝ) (p w : ℝ → ℝ) (l : ℝ) : Prop :=
  ∃ v e, Shape a b v e ∧ (∃ x ∈ Icc a b, v x ≠ 0) ∧
    ∀ x ∈ Ioo a b, HasDerivAt (fun y => p y * e y) (-(l * w x * v x)) x

def Ground (a b : ℝ) (p w : ℝ → ℝ) (l : ℝ) : Prop :=
  ∃ v e, Shape a b v e ∧ (∀ x ∈ Ioo a b, 0 < v x) ∧
    ∀ x ∈ Ioo a b, HasDerivAt (fun y => p y * e y) (-(l * w x * v x)) x

def Lower (a b : ℝ) (p w : ℝ → ℝ) (l : ℝ) : Prop :=
  ∀ u d, Shape a b u d → l * (∫ x in a..b, w x * u x^2) ≤ ∫ x in a..b, p x * d x^2

lemma compare (hab : a < b) (cp : ContinuousOn p (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < p x)
    (cw : ContinuousOn w (Icc a b)) (hv : Shape a b v e)
    (pv : ∀ x ∈ Ioo a b, 0 < v x) (cl : ContinuousOn L (Icc a b))
    (flux : ∀ x ∈ Ioo a b, HasDerivAt (fun y => p y * e y) (-L x) x)
    (sup : ∀ x ∈ Icc a b, l * w x * v x ≤ L x) : Lower a b p w l := by
  intro u d hu
  rw [← intervalIntegral.integral_const_mul]
  exact removeEps hab v _ hv.cu (continuousOn_const.mul (cw.mul (hu.cu.pow 2))) pv _
    (regular hab cp hp cw hu hv pv cl flux sup)

lemma below {m : ℝ} (hab : a < b) (cp : ContinuousOn p (Icc a b))
    (cw : ContinuousOn w (Icc a b)) (hw : ∀ x ∈ Icc a b, 0 < w x)
    (low : Lower a b p w l) (hm : Eigen a b p w m) : l ≤ m := by
  obtain ⟨v,e,hv,⟨z,hz,nz⟩,flux⟩ := hm
  have pos : 0 < ∫ x in a..b, w x * v x^2 :=
    intervalIntegral.integral_pos hab (cw.mul (hv.cu.pow 2))
      (fun x hx => mul_nonneg (hw _ (Ioc_subset_Icc_self hx)).le (sq_nonneg _))
      ⟨z,hz,mul_pos (hw _ hz) (sq_pos_of_ne_zero nz)⟩
  apply le_of_mul_le_mul_right _ pos
  apply (low v e hv).trans
  have h := parts hab cp hv hv (L := fun x => m * w x * v x)
    ((continuousOn_const.mul cw).mul hv.cu) flux
  rw [← intervalIntegral.integral_const_mul]
  apply le_of_eq
  convert! h.symm using 1 <;> congr 1 <;> ext x <;> ring

lemma first (hab : a < b) (cp : ContinuousOn p (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < p x)
    (cw : ContinuousOn w (Icc a b)) (hw : ∀ x ∈ Icc a b, 0 < w x)
    (g : Ground a b p w l) : IsLeast {m | Eigen a b p w m} l ∧ Lower a b p w l := by
  obtain ⟨v,e,hv,pv,flux⟩ := g
  have low := compare hab cp hp cw hv pv (L := fun x => l * w x * v x)
    ((continuousOn_const.mul cw).mul hv.cu) flux (l := l) (fun _ _ => le_rfl)
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hab
  exact ⟨⟨⟨v,e,hv,⟨z,Ioo_subset_Icc_self hz,(pv _ hz).ne'⟩,flux⟩,
    fun _ hm => below hab cp cw hw low hm⟩,low⟩

lemma groundBounds :
    (∀ (a b : ℝ) (p w : ℝ → ℝ) (l : ℝ), a < b → ContinuousOn p (Icc a b) →
      (∀ x ∈ Icc a b, 0 < p x) → ContinuousOn w (Icc a b) → (∀ x ∈ Icc a b, 0 < w x) →
      Ground a b p w l → IsLeast {m | Eigen a b p w m} l ∧ Lower a b p w l) ∧
    (∀ l, Ground 0 1 (fun x => 1/7+x) (fun _ => 1) l →
      3.08 < 1/(0.3240:ℝ) ∧ 1/0.3240 < l ∧ l ≤ 45/7 ∧ (45/7:ℝ) < 6.43) := by
  refine ⟨fun _ _ _ _ _ => first, ?_⟩
  intro l hl
  have cp : ContinuousOn (fun x : ℝ => 1/7+x) (Icc 0 1) := by fun_prop
  have hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < 1/7 + x := fun x hx => by linarith [hx.1]
  have hw : ∀ _ ∈ Icc (0:ℝ) 1, (0:ℝ) < 1 := fun _ _ => zero_lt_one
  obtain ⟨least,low⟩ := first zero_lt_one cp hp continuousOn_const hw hl
  have ht : Shape 0 1 (fun x => x*(1-x)) (fun x => 1-2*x) := by
    refine ⟨by fun_prop,by fun_prop,?_,by norm_num,by norm_num⟩
    intro x _
    convert! (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1) using 1
    ring
  have upper := low _ _ ht
  simp only [one_mul,trial.1,trial.2] at upper
  obtain ⟨v,e,L,cv,ce,cl,de,va,vb,pv,flux,sup⟩ := super
  have sv : Shape 0 1 v e := ⟨cv.continuousOn,ce.continuousOn,fun x _ => de x,va,vb⟩
  have h := compare zero_lt_one cp hp (w := fun _ => 1) continuousOn_const sv pv
    cl.continuousOn (fun x _ => flux x) (l := 3.1) (by simpa using sup)
  have lower := below zero_lt_one cp continuousOn_const hw h least.1
  exact ⟨by norm_num,by linarith,by linarith,by norm_num⟩


open Real

def speed (r w : ℝ → ℝ) (t x : ℝ) := r t * cos x ^ 2 + w t * sin x ^ 2

open scoped NNReal

lemma reconstruct (_hab : a < b) (cp : ContinuousOn p (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < p x) (cw : ContinuousOn w (Icc a b))
    (k : ℝ) (f : ℝ → ℝ) (cf : ContinuousOn f (Icc a b)) (fa : f a = 0) (fb : f b = π)
    (pf : ∀ t ∈ Ioo a b, 0 < f t ∧ f t < π)
    (df : ∀ t ∈ Ioo a b, HasDerivAt f (k * speed (fun x => (p x)⁻¹) w t (f t)) t) :
    Ground a b p w (k^2) := by
  let g := fun x => k * ((p x)⁻¹ - w x) * sin (f x) * cos (f x)
  let R := fun x => exp (∫ y in a..x, g y)
  have ci := cp.inv₀ (fun x hx => (hp x hx).ne')
  have cg : ContinuousOn g (Icc a b) :=
    ((continuousOn_const.mul (ci.sub cw)).mul (Real.continuous_sin.comp_continuousOn cf)).mul (Real.continuous_cos.comp_continuousOn cf)
  have dg (x) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun t => ∫ y in a..t, g y) (g x) (Icc a b) x := by
    have : Fact (x ∈ Icc a b) := ⟨hx⟩
    have hi : IntervalIntegrable g volume a x := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hx.1]
      exact cg.mono (Icc_subset_Icc_right hx.2)
    exact intervalIntegral.integral_hasDerivWithinAt_right hi
      (cg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (cg x hx)
  have cr : ContinuousOn R (Icc a b) := Real.continuous_exp.comp_continuousOn (show ContinuousOn (fun t => ∫ y in a..t, g y) (Icc a b) from fun x hx => (dg x hx).continuousWithinAt)
  have dr (x) (hx : x ∈ Ioo a b) : HasDerivAt R (R x * g x) x :=
    ((dg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).exp
  let v := fun x => R x * sin (f x)
  let e := fun x => k * R x * cos (f x) * (p x)⁻¹
  refine ⟨v,e,⟨cr.mul (Real.continuous_sin.comp_continuousOn cf), ((continuousOn_const.mul cr).mul (Real.continuous_cos.comp_continuousOn cf)).mul ci, ?_,
    by simp [v,fa],by simp [v,fb]⟩,?_,?_⟩
  · intro x hx
    apply ((dr x hx).mul (df x hx).sin).congr_deriv
    dsimp [e, g, speed]
    linear_combination k * R x * cos (f x) * (p x)⁻¹ * (sin_sq_add_cos_sq (f x))
  · intro x hx
    exact mul_pos (exp_pos _) (sin_pos_of_pos_of_lt_pi (pf x hx).1 (pf x hx).2)
  · intro x hx
    have h : HasDerivAt (fun y => k * R y * cos (f y)) (-(k^2*w x*v x)) x := by
      apply (((dr x hx).const_mul k).mul (df x hx).cos).congr_deriv
      dsimp [v,g,speed]
      linear_combination -k^2 * R x * w x * sin (f x) * (sin_sq_add_cos_sq (f x))
    apply h.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    dsimp [e]
    have hpy := (hp y hy).ne'
    field_simp

private lemma sqdiff {x y d : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hd : |x-y| ≤ d) :
    |x^2 - y^2| ≤ 2*d := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd (abs_nonneg _) (by norm_num)

lemma angle (a b : ℝ) (hab : a < b) (r w : ℝ → ℝ) (hr : ContinuousOn r (Icc a b))
    (hw : ContinuousOn w (Icc a b)) :
    ∃ θ : ℝ → ℝ → ℝ, Continuous (fun k => θ k b) ∧ ∀ k : ℝ, θ k a = 0 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (θ k) (k * speed r w t (θ k t)) (Icc a b) t := by
  obtain ⟨u, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) (hr.abs.add hw.abs)
  let M := |r u| + |w u|
  have hm' : ∀ t ∈ Icc a b, |r t| + |w t| ≤ M := fun _ ht => hm ht
  have hM : 0 ≤ M := by unfold M; positivity
  have bd (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) : |speed r w t x| ≤ M := by
    refine (abs_add_le _ _).trans (le_trans ?_ (hm' t ht))
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_cos_le_one x)))
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one x)))
  let K (k : ℝ) : ℝ≥0 := ⟨|k| * (M*2), by positivity⟩
  let v (k t x : ℝ) := k * speed r w t x
  have lip (k t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith (K k) (v k t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    unfold v
    rw [← mul_sub, abs_mul]
    change _ ≤ |k| * (M * 2) * |x-y|
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold speed
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub, mul_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |r t| * (2*|x-y|) + |w t| * (2*|x-y|) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (sqdiff (abs_cos_le_one _) (abs_cos_le_one _) (abs_cos_sub_cos_le x y)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left
          (sqdiff (abs_sin_le_one _) (abs_sin_le_one _) (abs_sin_sub_sin_le x y)) (abs_nonneg _))
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (hm' t ht) (by positivity)
  have sol (k : ℝ) : ∃ f : ℝ → ℝ, f a = 0 ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt f (v k t (f t)) (Icc a b) t := by
    let L : ℝ≥0 := ⟨|k| * M, by positivity⟩
    let R : ℝ≥0 := ⟨L * (b-a), mul_nonneg L.2 (sub_nonneg.mpr hab.le)⟩
    let a₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab.le⟩
    have h : IsPicardLindelof (v k) a₀ 0 R 0 L (K k) := by
      refine ⟨fun t ht => (lip k t ht).lipschitzOnWith, ?_, ?_, ?_⟩
      · intro x _
        exact continuousOn_const.mul ((hr.mul continuousOn_const).add (hw.mul continuousOn_const))
      · intro t ht x _
        unfold v
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (bd t ht x) (abs_nonneg _)
      · simp [a₀, R, max_eq_left (sub_nonneg.mpr hab.le)]
        exact le_rfl
    exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose θ init deriv using sol
  refine ⟨θ, ?_, fun k => ⟨init k, deriv k⟩⟩
  have d (k t : ℝ) (ht : t ∈ Ico a b) :
      HasDerivWithinAt (θ k) (v k t (θ k t)) (Ici t) t :=
    (deriv k t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  rw [continuous_iff_continuousAt]
  intro k
  have compare (l : ℝ) : dist (θ l b) (θ k b) ≤ gronwallBound 0 (K k) (|l-k| * M+0) (b-a) := by
    refine dist_le_of_approx_trajectories_ODE_of_mem (v := v k) (s := fun _ => univ)
      (εf := |l-k| * M) (εg := 0) (K := K k) (δ := 0)
      (fun t ht => (lip k t (mem_Icc_of_Ico ht)).lipschitzOnWith)
      (HasDerivWithinAt.continuousOn (deriv l)) (d l) ?_ (fun _ _ => trivial)
      (HasDerivWithinAt.continuousOn (deriv k)) (d k) (by simp) (fun _ _ => trivial)
      (by simp [init]) b (right_mem_Icc.mpr hab.le)
    intro t ht
    unfold v
    rw [Real.dist_eq, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (bd t (mem_Icc_of_Ico ht) _) (abs_nonneg _)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) compare ?_
  have c := (gronwallBound_continuous_ε 0 (K k) (b-a)).comp
    (show Continuous (fun l : ℝ => |l-k| * M+0) by fun_prop)
  simpa [Function.comp_def, gronwallBound_ε0_δ0] using c.tendsto k


/-- A uniform positive lower bound for the angular speed guarantees a
parameter where the endpoint is π. Strict increase excludes earlier hits. -/
lemma shoot (a b : ℝ) (hab : a < b) (r w : ℝ → ℝ)
    (hr : ContinuousOn r (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (pr : ∀ x ∈ Icc a b, 0 < r x) (pw : ∀ x ∈ Icc a b, 0 < w x)
    (ex : ∃ θ : ℝ → ℝ → ℝ, Continuous (fun k => θ k b) ∧
      ∀ k : ℝ, θ k a = 0 ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt (θ k) (k * speed r w t (θ k t)) (Icc a b) t) :
    ∃ (k : ℝ) (f : ℝ → ℝ), 0 < k ∧ ContinuousOn f (Icc a b) ∧ f a = 0 ∧ f b = π ∧
      (∀ t ∈ Ioo a b, 0 < f t ∧ f t < π) ∧
      ∀ t ∈ Ioo a b, HasDerivAt f (k * speed r w t (f t)) t := by
  obtain ⟨θ, endpt, eqn⟩ := ex
  obtain ⟨z,hz,rz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hr
  obtain ⟨y,hy,wy⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hw
  let m := min (r z) (w y)
  have pm : 0 < m := lt_min (pr z hz) (pw y hy)
  have bound (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) : m ≤ speed r w t x := by
    have lo : m ≤ min (r t) (w t) := min_le_min (rz ht) (wy ht)
    calc
      m = m * cos x ^ 2 + m * sin x ^ 2 := by rw [← mul_add, cos_sq_add_sin_sq, mul_one]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (le_min_iff.mp lo).1 (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_min_iff.mp lo).2 (sq_nonneg _))
  have ct (k : ℝ) : ContinuousOn (θ k) (Icc a b) :=
    fun x hx => ((eqn k).2 x hx).continuousWithinAt
  have dt (k : ℝ) (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (θ k) (k * speed r w x (θ k x)) x :=
    ((eqn k).2 x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have pb : 0 < b-a := sub_pos.mpr hab
  have step (k : ℝ) : ∃ c ∈ Ioo a b, θ k b = k * (speed r w c (θ k c) * (b-a)) := by
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (θ k)
      (fun t => k * speed r w t (θ k t)) hab (ct k) (dt k)
    rw [(eqn k).1, sub_zero, eq_div_iff pb.ne', mul_assoc] at e
    exact ⟨c,hc,e.symm⟩
  have zero : θ 0 b = 0 := by
    obtain ⟨c, _, e⟩ := step 0
    rwa [zero_mul] at e
  let K := π / (m * (b-a))
  have pK : 0 < K := by unfold K; positivity
  have hi : π ≤ θ K b := by
    obtain ⟨c, hc, e⟩ := step K
    calc
      π = K * (m * (b-a)) := (div_mul_cancel₀ _ (mul_pos pm pb).ne').symm
      _ ≤ K * (speed r w c (θ K c) * (b-a)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (bound c (Ioo_subset_Icc_self hc) _) pb.le) pK.le
      _ = θ K b := e.symm
  obtain ⟨k, hk, hit⟩ := intermediate_value_Icc pK.le endpt.continuousOn
    (show π ∈ Icc (θ 0 b) (θ K b) from ⟨zero.symm ▸ pi_pos.le, hi⟩)
  change θ k b = π at hit
  have pk : 0 < k := hk.1.lt_of_ne (by intro e; subst k; exact pi_pos.ne (zero.symm.trans hit))
  refine ⟨k, θ k, pk, ct k, (eqn k).1, hit, ?_, dt k⟩
  have mono : StrictMonoOn (θ k) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (ct k)
    intro x hx
    rw [interior_Icc] at hx
    rw [(dt k x hx).deriv]
    exact mul_pos pk (pm.trans_le (bound x (Ioo_subset_Icc_self hx) _))
  intro t ht
  have inside := Ioo_subset_Icc_self ht
  rw [← (eqn k).1, ← hit]
  exact ⟨mono (left_mem_Icc.mpr hab.le) inside ht.1, mono inside (right_mem_Icc.mpr hab.le) ht.2⟩


lemma existsGround (hab : a < b) (cp : ContinuousOn p (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < p x) (cw : ContinuousOn w (Icc a b))
    (hw : ∀ x ∈ Icc a b, 0 < w x) :
    ∃ l, IsLeast {m | Eigen a b p w m} l ∧ Ground a b p w l := by
  have ci := cp.inv₀ (fun x hx => (hp x hx).ne')
  obtain ⟨k,f,_,cf,fa,fb,pf,df⟩ := shoot a b hab (fun x => (p x)⁻¹) w ci cw
    (fun x hx => inv_pos.mpr (hp x hx)) hw (angle a b hab _ _ ci cw)
  have g := reconstruct hab cp hp cw k f cf fa fb pf df
  exact ⟨k^2,(first hab cp hp cw hw g).1,g⟩

/-- Both parts, with the minimum taken over the actual differential equation.
The first mode is constructed above, so no spectral expansion or positivity
theorem is required as input. -/
theorem squeeze :
    (∀ (a b : ℝ) (p w : ℝ → ℝ) (l : ℝ), a < b → ContinuousOn p (Icc a b) →
      (∀ x ∈ Icc a b, 0 < p x) → ContinuousOn w (Icc a b) → (∀ x ∈ Icc a b, 0 < w x) →
      IsLeast {m | Eigen a b p w m} l →
      ∀ u d, Shape a b u d → l * (∫ x in a..b, w x * u x^2) ≤ ∫ x in a..b, p x * d x^2) ∧
    (∃ l, IsLeast {m | Eigen 0 1 (fun x => 1/7+x) (fun _ => 1) m} l ∧
      3.08 < 1/(0.3240:ℝ) ∧ 1/0.3240 < l ∧ l ≤ 45/7 ∧ (45/7:ℝ) < 6.43) := by
  constructor
  · intro a b p w l hab cp hp cw hw least
    obtain ⟨m,hm,g⟩ := existsGround hab cp hp cw hw
    rw [least.unique hm]
    exact (first hab cp hp cw hw g).2
  · obtain ⟨l,hl,g⟩ := existsGround (a := 0) (b := 1) (p := fun x => 1/7+x)
      (w := fun _ => 1) zero_lt_one (by fun_prop) (fun x hx => by linarith [hx.1])
      continuousOn_const (fun _ _ => zero_lt_one)
    exact ⟨l,hl,groundBounds.2 l g⟩
end
end Arche.Lessons.Astra.AnaEndsTwoEnds1.Squeeze

import Mathlib
namespace Arche.Lessons.Astra.ClaimsHeatWave1.Five
open MeasureTheory Set Real Filter Topology
noncomputable section

abbrev E := ℝ × ℝ
def R : E := (1,0)
def T : E := (0,1)
def D (a : E) (m : E → ℝ) (x : E) := fderiv ℝ m x a
def w (m : E → ℝ) (x : E) := x.1^2 * D R m x + 3*x.1*m x

lemma swap {m : E → ℝ} {x : E} (hm : ContDiffAt ℝ 2 m x) (a b : E) :
    D a (D b m) x = D b (D a m) x := by
  have h := (hm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply h (differentiableAt_const b),
    fderiv_clm_apply h (differentiableAt_const a)]
  simpa using (hm.isSymmSndFDerivAt (by simp)).eq a b

lemma diff {m : E → ℝ} {x : E} (hm : ContDiffAt ℝ 3 m x) (a : E) :
    ContDiffAt ℝ 2 (D a m) x :=
  (hm.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const

lemma second {m : E → ℝ} {x : E} (hm : ContDiffAt ℝ 2 m x) (a : E) :
    DifferentiableAt ℝ (D a m) x :=
  ((hm.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := a))).differentiableAt (by simp)

lemma product {m f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hm : DifferentiableAt ℝ m x) (a : E) :
    D a (fun y => y.1^2 * f y + 3*y.1*m y) x =
    x.1^2 * D a f x + 2*x.1*a.1*f x + 3*x.1*D a m x + 3*a.1*m x := by
  have hi : DifferentiableAt ℝ (fun z : E => z.1) x := differentiableAt_fst
  unfold D
  rw [fderiv_fun_add (by fun_prop) (by fun_prop), fderiv_fun_mul (hi.fun_pow 2) hf,
    fderiv_fun_mul ((differentiableAt_const (3:ℝ)).fun_mul hi) hm, fderiv_fun_pow 2 hi,
    fderiv_fun_mul (differentiableAt_const _) hi]
  simp [fderiv_fst]
  ring

lemma addon {m f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hm : DifferentiableAt ℝ m x) :
    D R (fun y => 2*y.1*f y + 3*m y) x =
    2*f x + 2*x.1*D R f x + 3*D R m x := by
  have hi : DifferentiableAt ℝ (fun z : E => z.1) x := differentiableAt_fst
  unfold D
  rw [fderiv_fun_add (by fun_prop) (by fun_prop),
    fderiv_fun_mul ((differentiableAt_const (2:ℝ)).fun_mul hi) hf,
    fderiv_fun_mul (differentiableAt_const _) hm,
    fderiv_fun_mul (differentiableAt_const _) hi]
  simp [R,fderiv_fst]
  ring

theorem certificate (m : E → ℝ) (hm : ∀ y : E, 0 < y.1 → ContDiffAt ℝ 3 m y)
    (pde : ∀ y : E, 0 < y.1 → D T (D T m) y = D R (D R m) y + 4/y.1*D R m y)
    (x : E) (hx : 0 < x.1) : D T (D T (w m)) x = D R (D R (w m)) x := by
  have nb : ∀ᶠ y : E in 𝓝 x, 0 < y.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds hx)
  have md := (hm x hx).differentiableAt (by simp)
  have hd (a : E) := (diff (hm x hx) a).differentiableAt (by simp)
  have dd (a b : E) := second (diff (hm x hx) b) a
  have tt : D T (w m) =ᶠ[𝓝 x] (fun y => y.1^2 * D T (D R m) y + 3*y.1*D T m y) := by
    filter_upwards [nb] with y hy
    unfold w
    rw [product ((diff (hm y hy) R).differentiableAt (by simp))
      ((hm y hy).differentiableAt (by simp))]
    simp [T]
  have rr : D R (w m) =ᶠ[𝓝 x] (fun y => (y.1^2 * D R (D R m) y + 3*y.1*D R m y) +
      (2*y.1*D R m y + 3*m y)) := by
    filter_upwards [nb] with y hy
    unfold w
    rw [product ((diff (hm y hy) R).differentiableAt (by simp))
      ((hm y hy).differentiableAt (by simp))]
    simp [R]
    <;> ring
  have mixed : D T (D R m) =ᶠ[𝓝 x] D R (D T m) := by
    filter_upwards [nb] with y hy
    exact swap ((hm y hy).of_le (by norm_num)) T R
  have comm : D T (D T (D R m)) x = D R (D T (D T m)) x := by
    exact (congrArg (fun l : E →L[ℝ] ℝ => l T) mixed.fderiv_eq).trans
      (swap (diff (hm x hx) T) T R)
  have PDE : (fun y : E => y.1 * D T (D T m) y) =ᶠ[𝓝 x]
      (fun y => y.1 * D R (D R m) y + 4*D R m y) := by
    filter_upwards [nb] with y hy
    rw [pde y hy]
    field_simp
  have dp := congrArg (fun l : E →L[ℝ] ℝ => l R) PDE.fderiv_eq
  have hi : DifferentiableAt ℝ (fun z : E => z.1) x := differentiableAt_fst
  rw [fderiv_fun_mul hi (dd T T), fderiv_fun_add (hi.fun_mul (dd R R))
    ((differentiableAt_const _).fun_mul (hd R)), fderiv_fun_mul hi (dd R R),
    fderiv_fun_mul (differentiableAt_const _) (hd R)] at dp
  simp [R, fderiv_fst] at dp
  have e : x.1 * D T (D T m) x = x.1 * D R (D R m) x + 4 * D R m x :=
    PDE.eq_of_nhds
  have pd : x.1 * D R (D T (D T m)) x + D T (D T m) x =
      x.1 * D R (D R (D R m)) x + D R (D R m) x + 4 * D R (D R m) x := by
    simp only [R, D] at dp ⊢
    linarith
  have hadd (f g : E → ℝ) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
      D R (fun y => f y + g y) x = D R f x + D R g x := by
    unfold D
    rw [fderiv_fun_add hf hg]; rfl
  have rep (f g : E → ℝ) (a : E) (eq : f =ᶠ[𝓝 x] g) : D a f x = D a g x :=
    congrArg (fun l : E →L[ℝ] ℝ => l a) eq.fderiv_eq
  have drr := dd R R
  have dr := hd R
  rw [rep _ _ T tt,rep _ _ R rr,product (dd T R) (hd T) T,
    hadd _ _ (by fun_prop) (by fun_prop),product drr dr R,addon dr md,comm]
  simp only [T,R,mul_zero,zero_mul,add_zero,mul_one] at pd e ⊢
  linear_combination x.1*pd + 2*e

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Five

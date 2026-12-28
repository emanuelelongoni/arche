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
  rw [fderiv_fun_add (by fun_prop) (by fun_prop), fderiv_fun_mul (hi.pow 2) hf,
    fderiv_fun_mul ((differentiableAt_const _).mul hi) hm, fderiv_fun_pow 2 hi,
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
    fderiv_fun_mul ((differentiableAt_const _).mul hi) hf,
    fderiv_fun_mul (differentiableAt_const _) hm,
    fderiv_fun_mul (differentiableAt_const _) hi]
  simp [R,fderiv_fst]
  ring

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Five

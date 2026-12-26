import Mathlib
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.RealLog
abbrev M := Matrix (Fin 2) (Fin 2) ℝ

lemma half (B : M) : exp B = (exp ((1/2:ℝ) • B))^2 := by
  rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

lemma scalar_of_root (R : M) (r : ℝ) (hr : 0 < r)
    (h : (R^2 + r • (1:M)).det = 0) : R^2 = (-r) • (1:M) := by
  have e : (R^2 + r • (1:M)).det = (R.det-r)^2+r*(R 0 0+R 1 1)^2 := by
    simp [det_fin_two,sq,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [e] at h
  have hd : R.det = r := by
    nlinarith [sq_nonneg (R.det-r),mul_nonneg hr.le (sq_nonneg (R 0 0+R 1 1))]
  have ht : R 0 0+R 1 1 = 0 := by
    rw [hd,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at h
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hr.ne')
  rw [← hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq,Matrix.mul_apply,Fin.sum_univ_two,det_fin_two] <;>
    rw [show R 1 1 = -R 0 0 by linarith] <;> ring

theorem noRoots :
    (¬ ∃ R : M, R^2 = !![-1,0;0,-2]) ∧ (¬ ∃ R : M, R^2 = !![-1,1;0,-1]) := by
  constructor <;> rintro ⟨R,h⟩ <;>
    have e := scalar_of_root R 1 one_pos (by rw [h]; norm_num [det_fin_two]) <;> rw [h] at e
  · have := congrFun (congrFun e 1) 1
    norm_num at this
  · have := congrFun (congrFun e 0) 1
    norm_num at this


def embedC (J : M) (h : J*J = -1) : ℂ →+* M where
  toFun z := z.re • (1:M) + z.im • J
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp; module
  map_mul' := by
    intro z w
    simp only [Complex.mul_re,Complex.mul_im,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,h]
    module

lemma rot (a b : ℝ) (J : M) (h : J*J = -1) (nz : a ≠ 0 ∨ b ≠ 0) :
    ∃ B : M, exp B = a • (1:M) + b • J := by
  let z : ℂ := ⟨a,b⟩
  have ne : z ≠ 0 := by
    intro e
    exact nz.elim (fun f => f (congrArg Complex.re e)) (fun f => f (congrArg Complex.im e))
  have con : Continuous (embedC J h) := by
    change Continuous (fun z : ℂ => z.re • (1:M) + z.im • J)
    fun_prop
  refine ⟨embedC J h (Complex.log z),?_⟩
  erw [← NormedSpace.map_exp _ con,← Complex.exp_eq_exp_ℂ,Complex.exp_log ne]
  rfl

def splitMap (J : M) (h : J*J = 1) : ℝ × ℝ →+* M where
  toFun z := ((z.1+z.2)/2) • (1:M) + ((z.1-z.2)/2) • J
  map_zero' := by simp
  map_one' := by norm_num
  map_add' := by intros; simp; module
  map_mul' := by
    intro z w
    simp only [Prod.fst_mul,Prod.snd_mul,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      one_mul,mul_one,h]
    module

lemma splitLog (a b : ℝ) (J : M) (h : J*J = 1) (p : 0 < a+b) (q : 0 < a-b) :
    ∃ B : M, exp B = a • (1:M) + b • J := by
  let z := (Real.log (a+b),Real.log (a-b))
  have con : Continuous (splitMap J h) := by
    change Continuous (fun z : ℝ × ℝ => ((z.1+z.2)/2) • (1:M) + ((z.1-z.2)/2) • J)
    fun_prop
  refine ⟨splitMap J h z,?_⟩
  erw [← NormedSpace.map_exp _ con]
  change ((exp z).1 + (exp z).2)/2 • (1:M) + ((exp z).1-(exp z).2)/2 • J = _
  rw [Prod.fst_exp,Prod.snd_exp,← Real.exp_eq_exp_ℝ]
  dsimp [z]
  rw [Real.exp_log p,Real.exp_log q]
  module

end Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.RealLog

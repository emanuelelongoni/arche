import Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Shared

namespace Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Parallelogram
open Shared Real
open scoped ComplexConjugate
noncomputable section

variable {a d : ℝ}

private theorem factor (a d t u : ℝ) :
    G a a d t u - d^2 =
      4*a*sin ((u-t)/2)*(a*sin ((u-t)/2)-d*sin ((t+u)/2)) := by
  let x := (t+u)/2
  let w := (u-t)/2
  have ht : t = x-w := by unfold x w; ring
  have hu : u = x+w := by unfold x w; ring
  change G a a d t u - d^2 = 4*a*sin w*(a*sin w-d*sin x)
  rw [G, ht, hu, cos_add, cos_sub, sin_add, sin_sub]
  linear_combination 4*a^2*(sin w)^2 * sin_sq_add_cos_sq x

private theorem denom (ha : 0 < a) (hd : 0 < d) (hne : a ≠ d) (z : Circle) :
    (a : ℂ) - d*z.val ≠ 0 := by
  intro h
  have := congrArg norm (sub_eq_zero.mp h)
  exact hne (by simpa [norm_mul, Complex.norm_real, abs_of_pos ha, abs_of_pos hd] using this)

def second (ha : 0 < a) (hd : 0 < d) (hne : a ≠ d) (z : Circle) : Circle :=
  ⟨((a : ℂ)*z.val-d)/((a : ℂ)-d*z.val), by
    apply mem_sphere_zero_iff_norm.mpr
    have e : (a : ℂ)*z.val-d = z.val * conj ((a : ℂ)-d*z.val) := by
      have h : z.val * conj z.val = 1 := by simp [Complex.mul_conj']
      rw [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      linear_combination -(d : ℂ)*h
    rw [norm_div, e, norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj,
      div_self (norm_ne_zero_iff.mpr (denom ha hd hne z))]⟩

private theorem cont (ha : 0 < a) (hd : 0 < d) (hne : a ≠ d) :
    Continuous (second ha hd hne) := by
  apply Continuous.subtype_mk
  exact Continuous.div (by fun_prop) (by fun_prop) (denom ha hd hne)

def graph (f : Circle → Circle) := {p : Circle × Circle | p.2 = f p.1}

def circleGraph (f : Circle → Circle) (hf : Continuous f) : Circle ≃ₜ graph f where
  toFun z := ⟨(z,f z), rfl⟩
  invFun z := z.val.1
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl z.property.symm)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem diff (x w : ℝ) :
    (Circle.exp (x+w)).val - (Circle.exp (x-w)).val =
      (2*Complex.I*(Circle.exp x).val)*(sin w : ℂ) := by
  rw [sub_eq_add_neg x w, Circle.exp_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul]
  have e : (Circle.exp w).val - (Circle.exp (-w)).val = 2*Complex.I*(sin w : ℂ) := by
    simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    ring
  linear_combination (Circle.exp x).val*e

private theorem eqSecond (ha : 0 < a) (hd : 0 < d) (hne : a ≠ d) (z y : Circle) :
    y = second ha hd hne z ↔
      (a : ℂ)*(y.val-z.val) - d*(z.val*y.val-1) = 0 := by
  rw [Subtype.ext_iff]
  change y.val = ((a : ℂ)*z.val-d)/((a : ℂ)-d*z.val) ↔ _
  rw [eq_div_iff (denom ha hd hne z)]
  constructor <;> intro h <;> linear_combination h

private theorem lines (ha : 0 < a) (hd : 0 < d) (hne : a ≠ d) (t u : ℝ) :
    ((Circle.exp t, Circle.exp u) ∈ graph id ↔ sin ((u-t)/2) = 0) ∧
    ((Circle.exp t, Circle.exp u) ∈ graph (second ha hd hne) ↔
      a*sin ((u-t)/2)-d*sin ((t+u)/2) = 0) := by
  let x := (t+u)/2
  let w := (u-t)/2
  let m := 2*Complex.I*(Circle.exp x).val
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Circle.coe_ne_zero _)
  have e : (Circle.exp u).val - (Circle.exp t).val = m * (sin w : ℂ) := by
    rw [show u = x+w by unfold x w; ring, show t = x-w by unfold x w; ring]
    exact diff x w
  have p : (Circle.exp t).val*(Circle.exp u).val - 1 = m * (sin x : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.exp_add, show t+u = x+x by unfold x; ring]
    simpa [sub_self] using diff x x
  constructor
  · change Circle.exp u = Circle.exp t ↔ sin w = 0
    rw [Subtype.ext_iff, ← sub_eq_zero, e, mul_eq_zero, or_iff_right hm, Complex.ofReal_eq_zero]
  · change Circle.exp u = second ha hd hne (Circle.exp t) ↔ a*sin w-d*sin x = 0
    rw [eqSecond, e, p]
    have h : (a : ℂ)*(m*sin w)-d*(m*sin x) = m*((a*sin w-d*sin x : ℝ) : ℂ) := by
      push_cast; ring
    rw [h, mul_eq_zero, or_iff_right hm, Complex.ofReal_eq_zero]

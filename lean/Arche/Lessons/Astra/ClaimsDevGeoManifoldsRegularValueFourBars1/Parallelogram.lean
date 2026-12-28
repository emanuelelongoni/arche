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
      linear_combination (d : ℂ)*h
    rw [norm_div, e, norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj,
      div_self (norm_ne_zero_iff.mpr (denom ha hd hne z))]⟩

private theorem cont (ha : 0 < a) (hd : 0 < d) (hne : a ≠ d) :
    Continuous (second ha hd hne) := by
  have h : Continuous (fun z : Circle => z.val) := continuous_subtypeVal
  have num : Continuous (fun z : Circle => (a : ℂ)*z.val-d) := (continuous_const.mul h).sub continuous_const
  have den : Continuous (fun z : Circle => (a : ℂ)-d*z.val) := continuous_const.sub (continuous_const.mul h)
  exact Continuous.subtype_mk (num.div den (denom ha hd hne)) _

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
    simp only [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.sin_neg, Complex.cos_neg, Complex.ofReal_neg]
    ring
  linear_combination (Circle.exp x).val*e

private theorem eqSecond (ha : 0 < a) (hd : 0 < d) (hne : a ≠ d) (z y : Circle) :
    y = second ha hd hne z ↔
      (a : ℂ)*(y.val-z.val) - d*(z.val*y.val-1) = 0 := by
  rw [← Circle.coe_inj]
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
    simpa only [sub_self, Circle.exp_zero, Circle.coe_one, m] using diff x x
  constructor
  · change Circle.exp u = Circle.exp t ↔ sin w = 0
    rw [← Circle.coe_inj, ← sub_eq_zero, e, mul_eq_zero, or_iff_right hm, Complex.ofReal_eq_zero]
  · change Circle.exp u = second ha hd hne (Circle.exp t) ↔ a*sin w-d*sin x = 0
    rw [eqSecond, e, p]
    have h : (a : ℂ)*(m*sin w)-d*(m*sin x) = m*((a*sin w-d*sin x : ℝ) : ℂ) := by
      push_cast; ring
    rw [h, mul_eq_zero, or_iff_right hm, Complex.ofReal_eq_zero]

private theorem meet (ha : 0 < a) (hd : 0 < d) (hne : a ≠ d) :
    graph id ∩ graph (second ha hd hne) =
      {(Circle.exp 0, Circle.exp 0), (Circle.exp π, Circle.exp π)} := by
  have ep : Circle.exp π = -1 := Subtype.ext (by
    simp [Circle.coe_exp, Complex.exp_pi_mul_I])
  rw [ep, Circle.exp_zero]
  ext ⟨z,y⟩
  change (y = z ∧ y = second ha hd hne z) ↔ _
  rw [eqSecond]
  constructor
  · rintro ⟨rfl,h⟩
    have dd : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hh : y.val^2 = (1 : ℂ)^2 := by
      rw [sub_self, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero,
        or_iff_right dd, sub_eq_zero] at h
      simpa [sq] using h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h1|h1
    · have he : y = 1 := Subtype.ext h1
      simp [he]
    · have he : y = -1 := Subtype.ext h1
      simp [he]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp

theorem m5 (ha : 0 < a) (hd : 0 < d) (hne : a ≠ d) :
    (∀ t u, G a a d t u - d^2 =
      4*a*sin ((u-t)/2)*(a*sin ((u-t)/2)-d*sin ((t+u)/2))) ∧
    ∃ S T : Set (Circle × Circle),
      (∀ t u, ((Circle.exp t, Circle.exp u) ∈ S ↔ sin ((u-t)/2) = 0) ∧
        ((Circle.exp t, Circle.exp u) ∈ T ↔ a*sin ((u-t)/2)-d*sin ((t+u)/2) = 0)) ∧
      Positions a d a d = S ∪ T ∧ Nonempty (Circle ≃ₜ S) ∧ Nonempty (Circle ≃ₜ T) ∧
      S ∩ T = {(Circle.exp 0, Circle.exp 0), (Circle.exp π, Circle.exp π)} := by
  refine ⟨factor a d, graph id, graph (second ha hd hne), lines ha hd hne, ?_,
    ⟨circleGraph _ continuous_id⟩, ⟨circleGraph _ (cont ha hd hne)⟩, meet ha hd hne⟩
  ext ⟨z,y⟩
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  obtain ⟨u,rfl⟩ := Circle.exp_surjective y
  rw [Set.mem_union, (lines ha hd hne t u).1, (lines ha hd hne t u).2]
  change ‖(a : ℂ)*(Circle.exp t).val-(d+(a : ℂ)*(Circle.exp u).val)‖ = d ↔ _
  rw [← sq_eq_sq₀ (norm_nonneg _) hd.le, G_exp, ← sub_eq_zero, factor, mul_eq_zero,
    mul_eq_zero (a := 4*a), or_iff_right (by positivity : 4*a ≠ 0)]

end
end Arche.Lessons.Astra.ClaimsDevGeoManifoldsRegularValueFourBars1.Parallelogram

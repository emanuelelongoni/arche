import Arche.Lessons.Astra.NtExplicit1.Trivial

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.NtExplicit1.LogTail

open Complex MeasureTheory Set Filter
open scoped Real Topology

def L (u : ℝ) : ℂ := ((1/2 * Real.log (1 - 1 / u ^ 2) : ℝ) : ℂ)

variable {u x y : ℝ}

lemma lower (h : 2 ≤ u) : 1/2 ≤ 1 - 1 / u^2 := by
  have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ u^2 by nlinarith)
  linarith

lemma bound (h : 2 ≤ u) : ‖L u‖ ≤ 1 := by
  have z := lower h
  have p : 0 < 1 - 1 / u ^ 2 := by linarith
  have a := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) z
  rw [one_div,Real.log_inv] at a
  have b := Real.log_nonpos p.le (show 1 - 1 / u^2 ≤ 1 by
    exact sub_le_self _ (by positivity))
  rw [L, Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem int (hx : 2 ≤ x) (hy : 1 < y) :
    IntegrableOn (fun u : ℝ => L u * (u : ℂ)^(-(y:ℂ)-1)) (Ioi x) := by
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -y-1 < -1)
    (by linarith : 0 < x)).mono' (by unfold L; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have a := hx.trans (mem_Ioi.mp hu).le
  have p : 0 < u := by linarith
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos p,sub_re,neg_re,ofReal_re,one_re]
  exact mul_le_of_le_one_left (by positivity) (bound a)

lemma deriv_L (h : 2 ≤ u) : HasDerivAt L (Trivial.density u : ℂ) u := by
  have hp : 0 < u := by linarith
  have hn : 1 - 1 / u ^ 2 ≠ 0 := by linarith [lower h]
  have d := (((((hasDerivAt_id' u).pow 2).inv (show u^2 ≠ 0 by positivity)).const_sub 1).log
    (by simpa only [one_div,Pi.inv_apply,Pi.pow_apply] using hn)).const_mul (1/2)
  unfold L
  simp only [one_div,Pi.inv_apply,Pi.pow_apply] at d ⊢
  convert d.ofReal_comp using 1
  unfold Trivial.density
  congr 1
  have hh : 0 < u^2 - 1 := by nlinarith
  field_simp
  ring

lemma product (h : 2 ≤ u) (y : ℝ) :
    HasDerivAt (fun v : ℝ => L v * (v : ℂ)^(-(y:ℂ)))
      ((Trivial.density u : ℂ) * (u : ℂ)^(-(y:ℂ)) -
        (y : ℂ) * (L u * (u : ℂ)^(-(y:ℂ)-1))) u := by
  have d := ((hasDerivAt_id' (u : ℂ)).cpow_const (c := -(y:ℂ))
    (Or.inl (show 0 < (u : ℂ).re by rw [ofReal_re]; linarith))).comp_ofReal
  convert (deriv_L h).mul d using 1
  ring

lemma endpoint (hy : 1 < y) :
    Tendsto (fun u : ℝ => L u * (u : ℂ)^(-(y:ℂ))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop (by linarith : 0 < y))
  filter_upwards [eventually_ge_atTop (2:ℝ)] with u h
  have p : 0 < u := by linarith
  rw [norm_mul,norm_cpow_eq_rpow_re_of_pos p,neg_re,ofReal_re]
  exact mul_le_of_le_one_left (by positivity) (bound h)

theorem eq (hx : 2 ≤ x) (hy : 1 < y) :
    (y:ℂ) * (∫ u in Ioi x, L u * (u : ℂ)^(-(y:ℂ)-1)) =
      L x * (x:ℂ)^(-(y:ℂ)) + Trivial.J x y := by
  have i := Trivial.int hx (s := y) (by rw [ofReal_re]; linarith)
  have f := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u hu => product (hx.trans (mem_Ici.mp hu)) y)
    (i.sub ((int hx hy).const_mul (y:ℂ))) (endpoint hy)
  rw [integral_sub i ((int hx hy).const_mul _),integral_const_mul] at f
  unfold Trivial.J
  linear_combination -f

end Arche.Lessons.Astra.NtExplicit1.LogTail


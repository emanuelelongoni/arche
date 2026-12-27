import Mathlib
open Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Shape

def r (t : ℝ) := (√t)⁻¹
def u (φ : ℝ → ℝ) (x t : ℝ) := r t * φ (x * r t)

theorem certificate (φ : ℝ → ℝ) (h : ContDiff ℝ 2 φ) (h0 : deriv φ 0 = 0) :
    (∀ x t : ℝ, 0 < t → deriv (u φ x) t = deriv (deriv (fun y => u φ y t)) x) ↔
    ∀ s : ℝ, φ s = φ 0 * exp (-s^2/4) := by
  have d (s : ℝ) := (h.differentiable (by norm_num) s).hasDerivAt
  have dd (s : ℝ) := (h.differentiable_deriv_two s).hasDerivAt
  have dt (x t : ℝ) (ht : 0 < t) : deriv (u φ x) t =
      -(r t)^3 / 2 * (φ (x*r t) + x*r t * deriv φ (x*r t)) := by
    have dr : HasDerivAt r (-(r t)^3 / 2) t := by
      convert (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne' using 1
      · rfl
      · unfold r; field_simp
    rw [(dr.mul ((d (x*r t)).comp t (dr.const_mul x))).deriv (f := u φ x)]
    simp only [Function.comp_apply]; ring
  have dx (t : ℝ) : deriv (fun y => u φ y t) = fun y => r t * (deriv φ (y*r t) * (1*r t)) := by
    funext y
    exact (((d (y*r t)).comp y ((hasDerivAt_id' y).mul_const (r t))).const_mul (r t)).deriv
  have dxx (x t : ℝ) : deriv (deriv (fun y => u φ y t)) x = (r t)^3 * deriv (deriv φ) (x*r t) := by
    rw [dx]
    have hv := ((((dd (x*r t)).comp x ((hasDerivAt_id' x).mul_const (r t))).mul_const (1*r t)).const_mul (r t)).deriv
    exact hv.trans (by ring)
  let q := fun s : ℝ => deriv φ s + s * φ s / 2
  have dq (s : ℝ) : HasDerivAt q (deriv (deriv φ) s + (1 * φ s + s * deriv φ s)/2) s :=
    (dd s).add (((hasDerivAt_id' s).mul (d s)).div_const 2)
  let p := fun s : ℝ => φ s * exp (s^2/4)
  have dp (s : ℝ) : HasDerivAt p (q s * exp (s^2/4)) s := by
    convert (d s).mul ((((hasDerivAt_id' s).pow 2).div_const 4).exp) using 1
    unfold q; simp only [Pi.pow_apply]; ring
  calc
    _ ↔ ∀ s, deriv q s = 0 := by
      constructor
      · intro heat s
        have eq := heat s 1 one_pos
        rw [dt s 1 one_pos,dxx] at eq
        simp [r] at eq
        rw [(dq s).deriv]
        linarith
      · intro eq x t ht
        have e := eq (x * r t)
        rw [(dq _).deriv] at e
        rw [dt x t ht,dxx]
        linear_combination -(r t)^3 * e
    _ ↔ ∀ s, q s = 0 := by
      constructor
      · intro eq s
        rw [is_const_of_deriv_eq_zero (fun z => (dq z).differentiableAt) eq s 0]
        simp [q,h0]
      · intro eq s
        rw [show q = fun _ => 0 from funext eq,deriv_const]
    _ ↔ ∀ s, deriv p s = 0 := by
      simp only [fun s => (dp s).deriv, mul_eq_zero,Real.exp_ne_zero, or_false]
    _ ↔ ∀ s, p s = φ 0 := by
      constructor
      · intro eq s
        rw [is_const_of_deriv_eq_zero (fun z => (dp z).differentiableAt) eq s 0]
        simp [p]
      · intro eq s
        rw [show p = fun _ => φ 0 from funext eq,deriv_const]
    _ ↔ _ := by
      apply forall_congr'
      intro s
      rw [neg_div,Real.exp_neg,← div_eq_mul_inv,eq_div_iff (Real.exp_ne_zero _)]

end Arche.Lessons.Astra.ClaimsDevAnaSpreadRecoverTwoRods1.Shape

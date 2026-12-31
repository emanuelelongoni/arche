import Arche.Lessons.Astra.GeoEight1.Identities

noncomputable section
open Complex Filter Topology ModularForm EisensteinSeries
open scoped Real Manifold
namespace Arche.Lessons.Astra.GeoEight1.Rates
open Level Identities
set_option maxHeartbeats 1300000

def k : ℂ := 2 * π * I
lemma op : IsOpen Paths.H := isOpen_lt continuous_const continuous_im

lemma d2 (z : ℂ) (hz : z ∈ Paths.H) :
    HasDerivAt e2 (k * ((e2 z^2 - e4 z)/12)) z := by
  let w : UpperHalfPlane := ⟨z,hz⟩
  have hd : DifferentiableAt ℂ e2 z :=
    (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).differentiableAt (op.mem_nhds hz)
  have he := congrFun Derivative.normalizedDerivOfComplex_E₂ w
  change k⁻¹ * deriv e2 z = (12:ℂ)⁻¹ * ((E2 w^2 - E₄ w)) at he
  have kn : k ≠ 0 := by unfold k; exact mul_ne_zero (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)) I_ne_zero
  convert hd.hasDerivAt using 1
  simp only [e2,e4,UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  replace he := congrArg (fun y => k*y) he
  simp only [← mul_assoc,mul_inv_cancel₀ kn,one_mul] at he
  unfold w at he
  rw [he]
  ring

lemma d4 (z : ℂ) (hz : z ∈ Paths.H) :
    HasDerivAt e4 (k * ((e2 z*e4 z - e6 z)/3)) z := by
  let w : UpperHalfPlane := ⟨z,hz⟩
  have hd : DifferentiableAt ℂ e4 z :=
    (UpperHalfPlane.mdifferentiable_iff.mp E₄.holo').differentiableAt (op.mem_nhds hz)
  have he := congrFun Derivative.normalizedDerivOfComplex_E₄ w
  change k⁻¹ * deriv e4 z = (3:ℂ)⁻¹ * ((E2 w*E₄ w - E₆ w)) at he
  have kn : k ≠ 0 := by unfold k; exact mul_ne_zero (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)) I_ne_zero
  convert hd.hasDerivAt using 1
  simp only [e2,e4,e6,UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  replace he := congrArg (fun y => k*y) he
  simp only [← mul_assoc,mul_inv_cancel₀ kn,one_mul] at he
  unfold w at he
  rw [he]
  ring

lemma d6 (z : ℂ) (hz : z ∈ Paths.H) :
    HasDerivAt e6 (k * ((e2 z*e6 z - e4 z^2)/2)) z := by
  let w : UpperHalfPlane := ⟨z,hz⟩
  have hd : DifferentiableAt ℂ e6 z :=
    (UpperHalfPlane.mdifferentiable_iff.mp E₆.holo').differentiableAt (op.mem_nhds hz)
  have he := congrFun Derivative.normalizedDerivOfComplex_E₆ w
  change k⁻¹ * deriv e6 z = (2:ℂ)⁻¹ * ((E2 w*E₆ w - E₄ w^2)) at he
  have kn : k ≠ 0 := by unfold k; exact mul_ne_zero (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity)) I_ne_zero
  convert hd.hasDerivAt using 1
  simp only [e2,e4,e6,UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  replace he := congrArg (fun y => k*y) he
  simp only [← mul_assoc,mul_inv_cancel₀ kn,one_mul] at he
  unfold w at he
  rw [he]
  ring



lemma theta (z : ℂ) (hz : z ∈ Paths.H) (hn : U z * V z * W z ≠ 0) :
    HasDerivAt U (k*U z*(e2 z+U z+2*W z)/6) z ∧
    HasDerivAt W (k*W z*(e2 z-2*U z-W z)/6) z := by
  have du := (holoU.differentiableAt (op.mem_nhds hz)).hasDerivAt
  have dw := (holoW.differentiableAt (op.mem_nhds hz)).hasDerivAt
  have h4 := (((du.pow 2).add (du.mul dw)).add (dw.pow 2)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (op.mem_nhds hz) four)
  have h6 := (((((du.const_mul 2).add dw).mul (dw.sub du)).mul
    (du.add (dw.const_mul 2))).div_const 2).congr_of_eventuallyEq
    (Filter.eventually_of_mem (op.mem_nhds hz) six)
  have a := h4.unique (d4 z hz)
  have b := h6.unique (d6 z hz)
  rw [four z hz,six z hz] at a b
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply] at b
  rw [U_eq z] at hn
  have h : (27:ℂ)/2 * (U z * (U z + W z) * W z) ≠ 0 := mul_ne_zero (by norm_num) hn
  constructor
  · convert du using 1
    apply mul_left_cancel₀ h
    linear_combination -(-3/2*U z^2+3*U z*W z+3*W z^2)*a + (U z+2*W z)*b
  · convert dw using 1
    apply mul_left_cancel₀ h
    linear_combination (-3*U z^2-3*U z*W z+3/2*W z^2)*a - (2*U z+W z)*b


lemma dF (z : ℂ) (hz : z ∈ Paths.H) :
    HasDerivAt (fun y => A y ^ 2)
      (k * (5/6) * A z * (e2 z * A z + (e4 z^2 - e2 z*e6 z))) z := by
  convert ((((d2 z hz).mul (d4 z hz)).sub (d6 z hz)).pow 2) using 1
  · rfl
  simp only [Pi.mul_apply,Pi.sub_apply,A]
  ring

end Arche.Lessons.Astra.GeoEight1.Rates

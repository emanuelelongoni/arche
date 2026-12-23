import Mathlib
import Arche.Lessons.ModularForms.FourSquaresTheta

open UpperHalfPlane hiding I
open ModularForm ModularGroup Complex EisensteinSeries
open scoped Real MatrixGroups
namespace Arche.Lessons.ModularForms.FourSquaresEisenstein
open HalfPlane (HP)
open FourSquaresTheta (θ r4 up)
noncomputable section

def F := E2 ∘ ofComplex
def E (z : ℂ) := (4 * F (2*z) - F (z/2))/3

lemma period : Function.Periodic F 1 := E2_periodic

lemma invert (z : ℂ) (hz : 0 < z.im) :
    F (-1/z) = z^2 * F z + 6*z/(π*I) := by
  let w : ℍ := ⟨z,hz⟩
  have inv : -1/z = ((S • w : ℍ) : ℂ) := by
    rw [modular_S_smul]
    simp [w,div_eq_mul_inv]
  rw [inv,show z = (w : ℂ) from rfl]
  simp only [F,Function.comp_apply,ofComplex_apply,E2,Pi.smul_apply,smul_eq_mul,riemannZeta_two]
  rw [G2_S_transform w]
  have hw := ne_zero w
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  linear_combination -2 * (π : ℂ) * w * Complex.I_sq

lemma shift2 (z : ℂ) : F (z+2) = F z := by
  rw [show z+2=z+1+1 by ring,period,period]

lemma halfInv (z : ℂ) (hz : 0 < z.im) :
    F (-2/z) = z^2/4 * F (z/2) + 3*z/(π*I) := by
  have hh : 0 < (z/2).im := by simp; positivity
  rw [show -2/z = -1/(z/2) by ring, invert _ hh]
  ring

/-- nt.modforms.four-squares.proof, step 2. Cancellation of both correction terms. -/
theorem transforms (z : ℂ) (hz : 0 < z.im) :
    E (z+2) = E z ∧ E (-1/z) = -z^2 * E z := by
  constructor
  · unfold E
    rw [show 2*(z+2)=2*z+2+2 by ring,shift2,shift2,
        show (z+2)/2=z/2+1 by ring,period]
  · have hd : 0 < (2*z).im := by simp; positivity
    unfold E
    rw [show 2*(-1/z) = -2/z by ring,halfInv _ hz,
        show -1/z/2 = -1/(2*z) by ring,invert _ hd]
    ring

/-- nt.modforms.four-squares.proof, step 3. Two inversions with intervening translation. -/
theorem cusp (z : ℂ) (hz : 0 < z.im) :
    3 * E (1-1/z) = z^2 * (F (z/2) - F ((z-1)/2)) := by
  let w := (z-1)/2
  have hw : 0 < w.im := by simp [w,div_eq_mul_inv]; positivity
  have wn : w ≠ 0 := fun e => by simp [e] at hw
  let u := -2-1/w
  have hu : 0 < u.im := by
    have pos := (UpperHalfPlane.mk w hw).im_inv_neg_coe_pos
    simpa [u,sub_eq_add_neg] using pos
  have uw : u*w = -z := by unfold u; field_simp; unfold w; ring
  have uu : u^2*w+u = 2*z := by
    calc
      _ = u*(u*w+1) := by ring
      _ = u*(-2*w) := by rw [uw]; unfold w; ring
      _ = 2*z := by linear_combination -2*uw
  have un : u ≠ 0 := fun e => by simp [e] at hu
  have zn : z ≠ 0 := fun e => by simp [e] at hz
  have frac : (1-1/z)/2 = -1/u := by
    calc
      _ = w/z := by unfold w; field_simp
      _ = -1/u := by rw [div_eq_div_iff zn un,mul_comm w,uw,neg_one_mul]
  have trans : F u = F (-1/w) := by
    rw [← shift2 u,show u+2 = -1/w by unfold u; ring]
  have evalF : F ((1-1/z)/2) = z^2 * F w + 12*z/(π*I) := by
    rw [frac,invert _ hu,trans,invert _ hw]
    have sq : u^2*w^2 = z^2 := by rw [← mul_pow,uw,neg_sq]
    linear_combination F w * sq + (6/(π*I))*uu
  unfold E
  rw [show 2*(1-1/z) = -2/z+2 by ring,shift2,halfInv _ hz,evalF]
  change _ = z^2 * (F (z/2) - F w)
  ring

/-- The sum of the divisors. -/
def sigma (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ)

/-! The two functions for `Im z → ∞`. -/

open Filter Topology

lemma up_ofComplex {f : ℍ → ℂ} {l : ℂ} (h : Tendsto f atImInfty (𝓝 l)) :
    Tendsto (f ∘ ofComplex) up (𝓝 l) := h.comp tendsto_comap_im_ofComplex

lemma up_pos : ∀ᶠ z in up, 0 < z.im := preimage_mem_comap (Ioi_mem_atTop (0:ℝ))

lemma up_scale {f : ℂ → ℂ} {c d : ℝ} (hc : 0 < c) (h : ∀ z, (f z).im = c * z.im + d) :
    Tendsto f up up := by
  rw [tendsto_comap_iff]
  refine (tendsto_atTop_add_const_right _ d (tendsto_comap.const_mul_atTop hc)).congr fun z => ?_
  exact (h z).symm

/-- The coefficients of `E₂`. -/
def a (m : ℕ) : ℂ := if m = 0 then 1 else -24 * (sigma m : ℂ)

lemma F_sum {z : ℂ} (hz : 0 < z.im) : HasSum (fun m => a m * cexp (2*π*I*z)^m) (F z) := by
  have h := hasSum_qExpansion_E2 (z := ⟨z,hz⟩)
  have e : F z = E2 ⟨z,hz⟩ := by simp [F, ofComplex_apply_of_im_pos hz]
  rw [e]
  refine Eq.mp ?_ h
  congr 1
  funext m
  have : (ArithmeticFunction.sigma 1 m : ℂ) = (sigma m : ℂ) := by
    simp [sigma, ArithmeticFunction.sigma_one_apply]
  simp [a, this]

lemma F_limit : Tendsto F up (𝓝 1) := up_ofComplex tendsto_E2_atImInfty

/-- `E₂ = 1 - 24 q + ⋯`. -/
lemma F_first : Tendsto (fun z => (F z - 1) / cexp (2*π*I*z)) up (𝓝 (-24)) := by
  let g : ℍ → ℂ := fun z => (F z - 1) / cexp (2*π*I*z)
  have h (z : ℍ) : HasSum (fun m => a (m+1) • Function.Periodic.qParam 1 z ^ m) (g z) := by
    have s := (hasSum_nat_add_iff' 1).mpr (F_sum z.im_pos)
    have s' := s.div_const (cexp (2*π*I*z))
    have nz := Complex.exp_ne_zero (2*π*I*z)
    simp only [Finset.sum_range_one, pow_zero, mul_one] at s'
    have a0 : a 0 = 1 := by simp [a]
    rw [a0] at s'
    refine Eq.mp ?_ s'
    congr 1
    funext m
    simp only [Function.Periodic.qParam, ofReal_one, div_one, smul_eq_mul, pow_succ]
    field_simp
  have t := up_ofComplex (tendsto_atImInfty_of_hasSum_qExpansion one_pos h)
  have a1 : a (0+1) = -24 := by simp [a, sigma]
  rw [a1] at t
  refine t.congr' ?_
  filter_upwards [up_pos] with z hz
  simp [g, ofComplex_apply_of_im_pos hz]

/-- nt.modforms.four-squares.proof, step 3: the difference is `-48 e^(πiz) + ⋯`. -/
lemma difference : Tendsto (fun z => (F (z/2) - F ((z-1)/2)) / cexp (π*I*z)) up (𝓝 (-48)) := by
  have t1 := F_first.comp (up_scale (f := fun z => z/2) (c := 1/2) (d := 0) (by norm_num)
    (fun z => by simp; ring))
  have t2 := F_first.comp (up_scale (f := fun z => (z-1)/2) (c := 1/2) (d := 0) (by norm_num)
    (fun z => by simp; ring))
  have t := t1.add t2
  rw [show (-24 : ℂ) + -24 = -48 by norm_num] at t
  refine t.congr fun z => ?_
  have e1 : cexp (2*π*I*(z/2)) = cexp (π*I*z) := by congr 1; ring
  have e2 : cexp (2*π*I*((z-1)/2)) = -cexp (π*I*z) := by
    rw [show 2*π*I*((z-1)/2) = π*I*z - π*I by ring, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  simp only [Function.comp_apply, e1, e2]
  have := Complex.exp_ne_zero (π*I*z)
  field_simp
  ring

end
end Arche.Lessons.ModularForms.FourSquaresEisenstein

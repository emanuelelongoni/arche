import Mathlib
open UpperHalfPlane hiding I
open ModularForm ModularGroup Complex EisensteinSeries
open scoped Real
namespace Arche.Lessons.ModularForms.FourSquares
noncomputable section

/-- nt.modforms.four-squares.proof, step 1. Nonvanishing of the product
on the right of the specialized triple-product identity. -/
theorem product_ne_zero (p : ℂ) (hp : ‖p‖ < 1) :
    (∏' m : ℕ, (1 - p^(2*m+2)) * (1+p^(2*m+1))^2) ≠ 0 := by
  let a := fun m : ℕ => -(p^(2*m+2))
  let b := fun m : ℕ => p^(2*m+1)
  have geom := summable_norm_geometric_of_norm_lt_one hp
  have sa : Summable (fun m => ‖a m‖) := by
    simp only [a,norm_neg]
    exact geom.comp_injective (show Function.Injective (fun m : ℕ => 2*m+2) by intro i j e; dsimp at e; omega)
  have sb : Summable (fun m => ‖b m‖) :=
    geom.comp_injective (show Function.Injective (fun m : ℕ => 2*m+1) by intro i j e; dsimp at e; omega)
  have nz (x : ℂ) (hx : ‖x‖ < 1) : 1 + x ≠ 0 := by
    intro he
    have : x = -1 := by linear_combination he
    simp [this] at hx
  have na : ∀ m, 1 + a m ≠ 0 := by
    intro m
    apply nz
    simp only [a,norm_neg,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp (by omega)
  have nb : ∀ m, 1 + b m ≠ 0 := by
    intro m
    apply nz
    simp only [b,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp (by omega)
  have pa := tprod_one_add_ne_zero_of_summable na sa
  have pb := tprod_one_add_ne_zero_of_summable nb sb
  have ma := multipliable_one_add_of_summable sa
  have mb := multipliable_one_add_of_summable sb
  simp only [sub_eq_add_neg,sq]
  rw [ma.tprod_mul (mb.mul mb),mb.tprod_mul mb]
  exact mul_ne_zero pa (mul_ne_zero pb pb)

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

open Finset
def sigma (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ)

/-- nt.modforms.four-squares.proof, step 5. Remove the multiples of four
by the bijection d ↦ 4d. -/
theorem coefficient (n : ℕ) (hn : 0 < n) :
    8 * sigma n - (if 4 ∣ n then 32 * sigma (n/4) else 0) =
      8 * ∑ d ∈ n.divisors with ¬ 4 ∣ d, (d : ℤ) := by
  have split := sum_filter_add_sum_filter_not n.divisors (fun d => 4 ∣ d) (fun d => (d : ℤ))
  change _ + _ = sigma n at split
  by_cases h : 4 ∣ n
  · rw [ite_eq_left h]
    obtain ⟨m,rfl⟩ := h
    have hm : m ≠ 0 := by omega
    have eq : ((4*m).divisors.filter fun d => 4 ∣ d) =
        m.divisors.image (fun d => 4*d) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,mem_image]
      constructor
      · rintro ⟨⟨hd,_⟩,k,rfl⟩
        exact ⟨k,⟨(Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hd),hm⟩,rfl⟩
      · rintro ⟨k,⟨hk,_⟩,rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left _ hk,hn.ne'⟩,dvd_mul_right _ _⟩
    rw [eq,sum_image (by intro a _ b _ e; dsimp at e; omega)] at split
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    simp only [Nat.cast_mul,Nat.cast_ofNat,← mul_sum] at split
    unfold sigma at *
    linarith
  · have empty : (n.divisors.filter fun d => 4 ∣ d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hd
      obtain ⟨a,b⟩ := mem_filter.mp hd
      exact h (dvd_trans b (Nat.mem_divisors.mp a).1)
    rw [empty,sum_empty,zero_add] at split
    rw [ite_eq_right h,sub_zero,split]

end
end Arche.Lessons.ModularForms.FourSquares

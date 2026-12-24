import Mathlib
import Arche.Lessons.Conformal.Bloch
import Arche.Lessons.Conformal.Star

namespace Arche.Lessons.Conformal.Picard
open Set Metric Complex Real
variable {f : ℂ → ℂ}

lemma roots (d : Differentiable ℂ f) (n : ∀ z, f z ≠ 0) :
    ∃ g h : ℂ → ℂ, Differentiable ℂ g ∧ Differentiable ℂ h ∧
      ∀ z, f z = Complex.exp (g z) ∧ f z = h z ^ 2 := by
  obtain ⟨g,h,u,v,e⟩ := (Star.star isOpen_univ (mem_univ (0:ℂ))
    (convex_univ.starConvex (mem_univ _)) d.differentiableOn).2 (fun z _ => n z)
  exact ⟨g,h,differentiableOn_univ.mp u,differentiableOn_univ.mp v,fun z => e z trivial⟩

noncomputable def C (z : ℂ) := Complex.cos (π*z)

lemma liftCos (d : Differentiable ℂ f) (p : ∀ z, f z ≠ 1) (m : ∀ z, f z ≠ -1) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z, f z = C (F z) := by
  obtain ⟨_,g,_,dg,e⟩ := roots (f := fun z => 1-f z^2) (by fun_prop) (by
    intro z h
    exact mul_ne_zero (sub_ne_zero.mpr (p z)) (sub_ne_zero.mpr (m z)) (by linear_combination -h))
  have prod (z : ℂ) : (f z + I*g z)*(f z - I*g z) = 1 := by
    rw [← sq_sub_sq, mul_pow,I_sq,← (e z).2]
    ring
  obtain ⟨L,_,dl,_,l⟩ := roots (f := fun z => f z + I*g z) (by fun_prop)
    (fun z h => by have := prod z; rw [h,zero_mul] at this; exact zero_ne_one this)
  refine ⟨fun z => L z / (π*I),by fun_prop,fun z => ?_⟩
  have pn : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have inv : f z - I*g z = (f z + I*g z)⁻¹ := eq_inv_of_mul_eq_one_right (prod z)
  unfold C Complex.cos
  rw [neg_mul,show (π:ℂ)*(L z/(π*I))*I = L z by field_simp [I_ne_zero],
    Complex.exp_neg,← (l z).1,← inv]
  ring

lemma signCos (m : ℤ) : C m = 1 ∨ C m = -1 := by
  have h := Real.abs_cos_int_mul_pi m
  rcases eq_or_eq_neg_of_abs_eq (show |Real.cos (m*π)| = |(1:ℝ)| by rw [h,abs_one]) with e|e
  · left; unfold C; rw [mul_comm]; exact_mod_cast congrArg Complex.ofReal e
  · right; unfold C; rw [mul_comm]; exact_mod_cast congrArg Complex.ofReal e

lemma twice (d : Differentiable ℂ f) (p : ∀ z, f z ≠ 0) (q : ∀ z, f z ≠ 1) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z, 2*f z-1 = C (C (h z))) ∧
      ∀ z (m : ℤ), C (h z) ≠ m := by
  have a (z : ℂ) : 2*f z-1 ≠ 1 := fun e => q z (by linear_combination e/2)
  have b (z : ℂ) : 2*f z-1 ≠ -1 := fun e => p z (by linear_combination e/2)
  obtain ⟨F,D,E⟩ := liftCos (f := fun z => 2*f z-1) (by fun_prop) a b
  have avoid (z : ℂ) (m : ℤ) : F z ≠ m := by
    intro eq
    have H := E z
    rw [eq] at H
    exact (signCos m).elim (fun u => a z (H.trans u)) (fun u => b z (H.trans u))
  obtain ⟨h,dh,eh⟩ := liftCos D (by simpa using fun z => avoid z 1)
    (by simpa using fun z => avoid z (-1))
  exact ⟨h,dh,fun z => by rw [← eh,E],fun z m => by rw [← eh]; exact avoid z m⟩

lemma grid (m n : ℤ) (y : ℝ) (hy : Real.cosh y = n) :
    ∃ k : ℤ, C (m + (y/π:ℝ)*I) = k := by
  have eq : C (m + (y/π:ℝ)*I) = C m * (n:ℂ) := by
    have pn : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold C
    rw [mul_add,Complex.ofReal_div,show (π:ℂ)*(y/π*I) = y*I by field_simp,
      Complex.cos_add,Complex.cos_mul_I,← Complex.ofReal_cosh,hy,mul_comm (π:ℂ) (m:ℂ),
      Complex.sin_int_mul_pi,zero_mul,sub_zero]
    simp
  rw [eq]
  rcases signCos m with h|h
  · exact ⟨n,by simp [h]⟩
  · exact ⟨-n,by simp [h]⟩

lemma gap {x : ℝ} (hx : 1 ≤ x) :
    arcosh (x+1) ≤ arcosh x + arcosh 2 := by
  have h := Real.cosh_add (arcosh x) (arcosh 2)
  rw [cosh_arcosh hx,cosh_arcosh (by norm_num : (1:ℝ) ≤ 2),
    sinh_arcosh hx,sinh_arcosh (by norm_num : (1:ℝ) ≤ 2)] at h
  have pos := add_nonneg (arcosh_nonneg hx) (arcosh_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [← abs_of_nonneg (arcosh_nonneg (show 1 ≤ x+1 by linarith)),← abs_of_nonneg pos,
    ← Real.cosh_le_cosh,cosh_arcosh (by linarith),h]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (x^2-1)) (Real.sqrt_nonneg ((2:ℝ)^2-1))]

lemma halfGap : arcosh 2 < π/2 := by
  have e : 4 < Real.exp (π/2) := by
    have a : (4:ℝ)^2 < (Real.exp (π/2))^2 := by
      rw [← Real.exp_natCast_mul]
      apply lt_trans _ (Real.exp_lt_exp.mpr (show (3:ℕ)* (1:ℝ) < (2:ℕ)*(π/2) by
        norm_num; linarith [Real.pi_gt_three]))
      rw [Real.exp_natCast_mul]
      exact lt_trans (by norm_num : (4:ℝ)^2 < 2.7^3)
        (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide))
    nlinarith [Real.exp_pos (π/2)]
  rw [← Real.exp_lt_exp,exp_arcosh (by norm_num)]
  have h : √((2:ℝ)^2-1) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact lt_trans (add_lt_add_right h 2) (by linarith)

lemma height (t : ℝ) : ∃ n : ℤ, ∃ y : ℝ, Real.cosh y = n ∧ |y/π-t| < 1/2 := by
  let x := |t| * π
  have hx : 0 ≤ x := by unfold x; positivity
  let n := ⌊Real.cosh x⌋
  have hn : (1:ℝ) ≤ n := by
    exact_mod_cast (Int.le_floor.mpr (by simp) : (1:ℤ) ≤ n)
  have l := (arcosh_le_arcosh (by linarith : (0:ℝ)<n)
    (by linarith [Real.one_le_cosh x])).mpr (Int.floor_le (Real.cosh x))
  have u := (arcosh_lt_arcosh (by linarith [Real.one_le_cosh x] : 0 < Real.cosh x)
    (by linarith : (0:ℝ)<n+1)).mpr (Int.lt_floor_add_one (Real.cosh x))
  rw [arcosh_cosh hx] at l u
  have low : |t| - 1/2 < arcosh n / π := by
    rw [lt_div_iff₀ Real.pi_pos]
    unfold x at u
    linarith [gap hn,halfGap]
  have high : arcosh n / π ≤ |t| := (div_le_iff₀ Real.pi_pos).mpr l
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at low high
    exact ⟨n,arcosh n,cosh_arcosh hn,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · rw [abs_of_nonpos h] at low high
    refine ⟨n,-arcosh n,by rw [Real.cosh_neg,cosh_arcosh hn],?_⟩
    rw [neg_div]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma denseGrid (c : ℂ) : ∃ w ∈ ball c 1, ∃ k : ℤ, C w = k := by
  obtain ⟨n,y,h,b⟩ := height c.im
  let m := round c.re
  let w : ℂ := m + (y/π:ℝ)*I
  refine ⟨w,?_,grid m n y h⟩
  rw [mem_ball,dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  simp only [w,sub_re,add_re,intCast_re,mul_I_re,ofReal_im,neg_zero,add_zero,
    sub_im,add_im,intCast_im,mul_I_im,ofReal_re,zero_add]
  rw [abs_sub_comm (m:ℝ)]
  unfold m
  linarith [abs_sub_round c.re]

lemma zeroOne (d : Differentiable ℂ f) (p : ∀ z, f z ≠ 0) (q : ∀ z, f z ≠ 1) :
    ∀ z, f z = f 0 := by
  obtain ⟨h,dh,eq,miss⟩ := twice d p q
  have const : ∀ z, h z = h 0 := by
    by_contra nc
    obtain ⟨c,hc⟩ := Bloch.entire dh nc 1 zero_lt_one
    obtain ⟨w,hw,k,ek⟩ := denseGrid c
    obtain ⟨z,rfl⟩ := hc hw
    exact miss z k ek
  intro z
  have e := eq z
  rw [const z,← eq 0] at e
  linear_combination e/2

/-- ana.conformal.picard.proof. Two cosine lifts exclude a grid meeting every unit disc. -/
theorem picard (d : Differentiable ℂ f) {a b : ℂ} (ab : a ≠ b)
    (p : ∀ z, f z ≠ a) (q : ∀ z, f z ≠ b) : ∀ z, f z = f 0 := by
  have ne := sub_ne_zero.mpr ab.symm
  have e := zeroOne (f := fun z => (f z-a)/(b-a)) (by fun_prop)
    (fun z => div_ne_zero (sub_ne_zero.mpr (p z)) ne)
    (fun z h => q z (sub_left_inj.mp ((div_eq_one_iff_eq ne).mp h)))
  exact fun z => sub_left_inj.mp ((div_left_inj₀ ne).mp (e z))

end Arche.Lessons.Conformal.Picard

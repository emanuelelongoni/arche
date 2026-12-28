import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway1.Momentum
open Set

theorem positions {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m n : ℝ) (h : m+n ≠ 0) (x y r c : E) (hr : r = x-y)
    (hc : c = (m+n)⁻¹ • (m • x + n • y)) :
    x-c = (n/(m+n)) • r ∧ y-c = (-m/(m+n)) • r := by
  subst r c
  have a : ∀ z : E, (m+n)⁻¹ • ((m+n) • z) = z := inv_smul_smul₀ h
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul]
  constructor
  · rw [← sub_eq_zero,← sub_add_eq_sub_sub,← smul_add,show m • x + n • y + n • (x-y) = (m+n) • x by module,a,sub_self]
  · rw [← sub_eq_zero,← sub_add_eq_sub_sub,← smul_add,show m • x + n • y + -m • (x-y) = (m+n) • y by module,a,sub_self]

theorem ejection (m v q d u : ℝ) (hm : m ≠ 0)
    (h : m*v = (m-q)*(v+d) + q*(v+d-u)) : d = u*q/m := by
  apply (eq_div_iff hm).mpr
  linarith

lemma stays {T : ℝ} (h : 0 ≤ T) (f : ℝ → ℝ)
    (d : ∀ t ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) t) : f T = f 0 := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
    (f:=f) (f':=fun _ => (0:ℝ)) (fun t ht => (d t ht).continuousWithinAt)
    (fun t ht => (d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    intervalIntegrable_const
  apply sub_eq_zero.mp; simpa using e.symm

theorem apple (x y v w a b : ℝ → ℝ) (T : ℝ) (h : 0 ≤ T)
    (x0 : x 0 = 0) (y0 : y 0 = 6) (v0 : v 0 = 0) (w0 : w 0 = 0)
    (laws : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t ∧
      HasDerivWithinAt y (w t) (Icc 0 T) t ∧ HasDerivWithinAt v (a t) (Icc 0 T) t ∧
      HasDerivWithinAt w (b t) (Icc 0 T) t ∧ 50*a t + 70*b t = 0) :
    (x T = y T → x T = 3.5 ∧ y T = 3.5) ∧ y T = 6 - 5*x T/7 := by
  have mom (t : ℝ) (ht : t ∈ Icc 0 T) : 50*v t + 70*w t = 0 := by
    have e := stays ht.1 (fun z => 50*v z + 70*w z) (by
      intro z hz
      have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      obtain ⟨_,_,dv,dw,n⟩ := laws z (sub hz)
      exact (((dv.const_mul 50).add (dw.const_mul 70)).mono sub).congr_deriv n)
    simpa [v0,w0] using e
  have e := stays h (fun z => 50*x z + 70*y z) (by
    intro t ht
    obtain ⟨dx,dy,_⟩ := laws t ht
    exact ((dx.const_mul 50).add (dy.const_mul 70)).congr_deriv (mom t ht))
  rw [x0,y0] at e
  constructor
  · intro eq; constructor <;> linarith
  · linarith
end Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway1.Momentum

import Mathlib
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace Arche.Lessons.LatticePoints.HalfPlaneUnique

def Interior (z : ℍ) := 1 < ‖(z : ℂ)‖ ∧ |z.re| < 1/2

private lemma quadratic (c d : ℤ) (h : c ≠ 0 ∨ d ≠ 0) :
    1 ≤ (c : ℝ)^2 - |(c : ℝ)*d| + (d : ℝ)^2 := by
  have t : 1 ≤ c^2 - |c*d| + d^2 := by
    have pos : 0 < c^2+d^2 := by
      rcases h with h|h
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg d]
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg c]
    have ge : 0 < c^2 - |c*d| + d^2 := by
      rcases le_total 0 (c*d) with p|p
      · rw [abs_of_nonneg p]; nlinarith [sq_nonneg (c-d)]
      · rw [abs_of_nonpos p]; nlinarith [sq_nonneg (c+d)]
    omega
  exact_mod_cast t

private lemma large (z : ℍ) (hz : Interior z) (c d : ℤ) (hc : c ≠ 0) :
    1 < Complex.normSq (c*(z:ℂ)+d) := by
  have h := mul_lt_mul_of_pos_left (show 1 < ‖(z : ℂ)‖^2 by nlinarith [hz.1])
    (sq_pos_of_ne_zero (show (c:ℝ) ≠ 0 by exact_mod_cast hc))
  have cross : -|(c:ℝ)*d| ≤ 2*c*d*z.re := by
    have a := mul_le_mul_of_nonneg_left hz.2.le (abs_nonneg ((c:ℝ)*d))
    rw [← abs_mul] at a
    linarith [neg_le_abs ((c:ℝ)*d*z.re)]
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  simp only [Complex.normSq_apply, Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero,sub_zero]
  change -_ ≤ _ * (z:ℂ).re at cross
  linarith [quadratic c d (.inl hc)]

private lemma rising (z : ℍ) (g : SL(2,ℤ)) (hz : Interior z)
    (up : z.im ≤ (g • z).im) : g 1 0 = 0 := by
  by_contra hc
  have h := large z hz (g 1 0) (g 1 1) hc
  rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply] at up
  exact (div_lt_self z.im_pos h).not_ge up

/-- geo.lattice.half-plane-unique.proof -/
theorem unique (z : ℍ) (g : SL(2,ℤ)) (hz : Interior z) (hw : Interior (g • z)) :
    (g = 1 ∨ g = -1) ∧ g • z = z := by
  have hc : g 1 0 = 0 := by
    rcases le_total z.im (g • z).im with h|h
    · exact rising z g hz h
    · have t := rising (g • z) g⁻¹ hw (by rwa [inv_smul_smul])
      simpa [SpecialLinearGroup.coe_inv,adjugate_fin_two] using t
  have det := g.property
  rw [det_fin_two,hc,mul_zero,sub_zero] at det
  have signs : (g 0 0 = 1 ∧ g 1 1 = 1) ∨ (g 0 0 = -1 ∧ g 1 1 = -1) := by
    have e := Int.isUnit_iff.mp (show IsUnit (g 0 0) from ⟨⟨_,g 1 1,det,(mul_comm _ _).trans det⟩,rfl⟩)
    rcases e with e|e
    · left; exact ⟨e,by rwa [e,one_mul] at det⟩
    · right; exact ⟨e,by rw [e,neg_one_mul] at det; linarith⟩
  have strip := abs_lt.mp hz.2
  have other := abs_lt.mp hw.2
  change _ < ((↑(g • z) : ℂ)).re ∧ ((↑(g • z) : ℂ)).re < _ at other
  rw [coe_specialLinearGroup_apply] at other
  have pm : g = 1 ∨ g = -1 := by
    rcases signs with ⟨a,d⟩|⟨a,d⟩
    · simp [hc,a,d] at other
      have b : g 0 1 = 0 := by
        have t : (-1:ℝ) < g 0 1 ∧ (g 0 1:ℝ) < 1 := by constructor <;> linarith
        have : (-1:ℤ) < g 0 1 ∧ g 0 1 < 1 := by exact_mod_cast t
        omega
      left; ext i j; fin_cases i <;> fin_cases j <;> simp [a,b,hc,d]
    · simp [hc,a,d,div_neg] at other
      have b : g 0 1 = 0 := by
        have t : (-1:ℝ) < g 0 1 ∧ (g 0 1:ℝ) < 1 := by constructor <;> linarith
        have : (-1:ℤ) < g 0 1 ∧ g 0 1 < 1 := by exact_mod_cast t
        omega
      right; ext i j; fin_cases i <;> fin_cases j <;> simp [a,b,hc,d]
  refine ⟨pm,?_⟩
  rcases pm with rfl|rfl
  · exact one_smul _ _
  · rw [ModularGroup.SL_neg_smul,one_smul]

end Arche.Lessons.LatticePoints.HalfPlaneUnique

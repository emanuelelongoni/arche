import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.StringFit
noncomputable section

open intervalIntegral

def u (x : ℝ) := x*(1-x)/2

/-- The area under the unit hat on [a,b] with apex p. -/
def load (a p b : ℝ) :=
  (∫ x in a..p, (x-a)/(p-a)) + (∫ x in p..b, (b-x)/(b-p))

/-- Testing with this hat gives the left chord slope minus the right
chord slope, since the two integrals of the hat derivative are 1 and -1. -/
def row (a p b A U B : ℝ) :=
  (U-A)/(p-a) - (B-U)/(b-p) = load a p b

lemma area {a p b : ℝ} (h : a < p) (k : p < b) : load a p b = (b-a)/2 := by
  have ha := sub_ne_zero.mpr h.ne'
  have hb := sub_ne_zero.mpr k.ne'
  unfold load
  rw [integral_div,integral_div,integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [integral_id]
  field_simp
  ring

lemma exact_row {a p b : ℝ} (h : a < p) (k : p < b) :
    row a p b (u a) (u p) (u b) := by
  have ha := sub_ne_zero.mpr h.ne'
  have hb := sub_ne_zero.mpr k.ne'
  rw [row,area h k]
  unfold u
  field_simp
  ring

lemma one {p U : ℝ} (h : 0 < p) (k : p < 1) :
    row 0 p 1 0 U 0 ↔ U = u p := by
  have hp := sub_ne_zero.mpr k.ne'
  rw [row,area h k,u]
  field_simp
  constructor <;> intro H <;> linarith

theorem opening :
    u 0 = 0 ∧ u 1 = 0 ∧
    (∀ x, HasDerivAt u (1/2-x) x ∧ HasDerivAt (fun y : ℝ => 1/2-y) (-1) x) ∧
    (∀ U, row 0 (1/2) 1 0 U 0 ↔ U = 1/8) ∧ u (1/2) = 1/8 ∧
    ∀ A B C : ℝ,
      row 0 0.1 0.3 0 A B ∧ row 0.1 0.3 0.7 A B C ∧ row 0.3 0.7 1 B C 0 ↔
      A = u 0.1 ∧ B = u 0.3 ∧ C = u 0.7 := by
  refine ⟨by norm_num [u],by norm_num [u],?_,?_,by norm_num [u],?_⟩
  · intro x
    constructor
    · unfold u
      convert ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).div_const 2 using 1
      ring
    · exact (hasDerivAt_id' x).const_sub _
  · intro U
    rw [one (by norm_num) (by norm_num)]
    norm_num [u]
  · intro A B C
    rw [row,row,row,area (by norm_num) (by norm_num),area (by norm_num) (by norm_num),
      area (by norm_num) (by norm_num)]
    norm_num [u]
    constructor <;> rintro ⟨h,k,l⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.StringFit

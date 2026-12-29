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

/-- Split the integral at the apex, where the derivative is immaterial. -/
def error (p U : ℝ) :=
  (∫ x in (0:ℝ)..p, (1/2 - x - U/p)^2) +
  (∫ x in p..1, (1/2 - x - (-U)/(1-p))^2)

lemma piece (a b c : ℝ) :
    (∫ x in a..b, (1/2 - x - c)^2) =
      (b+c-1/2)^3 / 3 - (a+c-1/2)^3 / 3 := by
  apply integral_eq_sub_of_hasDerivAt (f := fun x => (x+c-1/2)^3/3)
  · intro x _
    convert ((((hasDerivAt_id' x).add_const c).sub_const (1/2)).pow 3).div_const 3 using 1
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem corner (p : ℝ) (hp : 0 < p) (h1 : p < 1) :
    (∃! U, row 0 p 1 0 U 0) ∧
    ∀ U, row 0 p 1 0 U 0 →
      error p U = (1-3*p+3*p^2)/12 ∧ 1/48 ≤ error p U ∧
      (error p U = 1/48 ↔ p = 1/2) := by
  simp only [one hp h1]
  refine ⟨⟨u p,rfl,fun _ e => e⟩,?_⟩
  intro U h
  subst U
  have a : u p / p = (1-p)/2 := by rw [u]; field_simp
  have b : -u p / (1-p) = -p/2 := by
    have := sub_pos.mpr h1
    rw [u]
    field_simp
  have e : error p (u p) = 1/48 + (p-1/2)^2/4 := by
    rw [error,piece,piece,a,b]
    ring
  rw [e]
  refine ⟨by ring, by nlinarith [sq_nonneg (p-1/2)], ?_⟩
  constructor
  · intro h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (p-1/2)^2 = 0))
  · intro h
    rw [h]
    norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.StringFit

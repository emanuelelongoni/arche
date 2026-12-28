import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake1.Circles
open Complex Real
open scoped RealInnerProductSpace

/-- Both partial derivatives exist, and their difference is the scalar curl. -/
def HasCurl (F : ℂ → ℂ) (x y c : ℝ) : Prop :=
  ∃ u v : ℝ, HasDerivAt (fun t : ℝ => (F (t + y * I)).im) u x ∧
    HasDerivAt (fun t : ℝ => (F (x + t * I)).re) v y ∧ u - v = c

/-- The counterclockwise parametrization is R exp(it). -/
def work (F : ℂ → ℂ) (R : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..2*π, ⟪F (circleMap 0 R t), deriv (circleMap 0 R) t⟫

def turn (z : ℂ) := z * I

def hole (z : ℂ) := z * I / (‖z‖:ℂ)^2

lemma coords (x y : ℝ) :
    (turn (x+y*I)).re = -y ∧ (turn (x+y*I)).im = x := by
  simp [turn]

lemma hole_coords (x y : ℝ) :
    (hole (x+y*I)).re = -y / (x^2+y^2) ∧ (hole (x+y*I)).im = x / (x^2+y^2) := by
  have sq : ‖(x:ℂ)+y*I‖^2 = x^2+y^2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp [pow_two]
  unfold hole
  rw [← Complex.ofReal_pow,sq]
  simp [-Complex.ofReal_add,-Complex.ofReal_pow]

theorem merry :
    (∀ x y : ℝ, HasCurl turn x y 2) ∧ ∀ R : ℝ, work turn R = 2*π*R^2 := by
  constructor
  · intro x y
    refine ⟨1,-1,?_,?_,by norm_num⟩
    · simpa [turn] using (hasDerivAt_id' x)
    · simpa [turn] using! (hasDerivAt_id' y).neg
  · intro R
    simp [work,turn,deriv_circleMap,norm_circleMap_zero]

theorem punctured :
    (∀ x y : ℝ, (x:ℂ)+y*I ≠ 0 → HasCurl hole x y 0) ∧
      ∀ R : ℝ, 0 < R → work hole R = 2*π := by
  constructor
  · intro x y h
    have ne : x^2+y^2 ≠ 0 := by
      intro e
      have hx : x = 0 := by nlinarith [sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x]
      exact h (by simp [hx,hy])
    unfold HasCurl
    simp_rw [(hole_coords _ _).1,(hole_coords _ _).2]
    refine ⟨_,_,(hasDerivAt_id' x).div (((hasDerivAt_id' x).pow 2).add_const (y^2)) ne,
      (hasDerivAt_id' y).neg.div (((hasDerivAt_id' y).pow 2).const_add (x^2)) ne,?_⟩
    simp only [Pi.neg_apply]
    ring
  · intro R hR
    have one (t : ℝ) : ⟪hole (circleMap 0 R t), deriv (circleMap 0 R) t⟫ = 1 := by
      rw [deriv_circleMap,hole,← Complex.ofReal_pow, div_eq_mul_inv,mul_comm,
        ← Complex.ofReal_inv,← Complex.real_smul,real_inner_smul_left,
        real_inner_self_eq_norm_sq,norm_mul,norm_I,mul_one,norm_circleMap_zero,abs_of_pos hR]
      exact inv_mul_cancel₀ (by positivity)
    unfold work
    simp_rw [one]
    simp

end Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake1.Circles

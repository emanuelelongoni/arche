import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Plane
abbrev Coeff := ℝ → ℝ → ℝ
def closed (P Q : Coeff) := ∀ x y, deriv (fun t => Q t y) x = deriv (P x) y

theorem choices :
    closed (fun _ y => y) (fun x _ => x) ∧
    ¬ closed (fun _ y => y) (fun x _ => -x) ∧
    closed (fun x _ => x) (fun _ y => y^2) ∧
    ¬ closed (fun _ _ => 0) (fun x _ => x) := by
  simp [closed,deriv.fun_neg]

def border (P Q : Coeff) (a b c d : ℝ) :=
  (∫ x in a..b, P x c) + (∫ y in c..d, Q b y) +
  (∫ x in b..a, P x d) + (∫ y in d..c, Q a y)

theorem square :
    border (fun _ _ => 0) (fun x _ => x) 0 3 0 2 = 6 := by
  norm_num [border,intervalIntegral.integral_const]

def height (f : Coeff) :=
  f 0 0 = 0 ∧ ∀ x y : ℝ, HasDerivAt (fun t => f t y) (2*x*y) x ∧
    HasDerivAt (f x) (x^2+1) y

theorem find :
    height (fun x y => x^2*y + y) ∧ ∀ f, height f → f 2 3 = 15 := by
  constructor
  · refine ⟨by norm_num, fun x y => ⟨?_,?_⟩⟩
    · convert (((hasDerivAt_id' x).pow 2).mul_const y).add_const y using 1
      ring
    · simpa using ((hasDerivAt_id' y).const_mul (x^2)).add (hasDerivAt_id' y)
  · intro f h
    have a := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2)
      (fun t _ => (h.2 t 0).1)
      ((show Continuous (fun t : ℝ => 2*t*0) by fun_prop).intervalIntegrable _ _)
    have b := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 3)
      (fun t _ => (h.2 2 t).2) (intervalIntegrable_const)
    norm_num [h.1,intervalIntegral.integral_const] at a b
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable2.Plane

import Mathlib

open scoped Gradient RealInnerProductSpace

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Gradient

noncomputable section

variable {n : ℕ}
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def euler (f : Space n → Space n) (x : Space n) (h : ℝ) := x + h • f x

theorem explicit_step (U : Space n → ℝ) (hd : Differentiable ℝ U) (x : Space n) (h : ℝ) :
    HasGradientAt U (∇ U x) x ∧
    euler (fun y => -∇ U y) x h = x - h • ∇ U x :=
  ⟨(hd x).hasGradientAt, by simp [euler,sub_eq_add_neg]⟩

variable {U : Space n → ℝ}

lemma straight (x d : Space n) : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x

lemma directional (hd : Differentiable ℝ U) (x d : Space n) :
    HasDerivAt (fun t : ℝ => U (x + t • d)) ⟪∇ U x,d⟫ 0 := by
  rw [inner_gradient_left]
  simpa [Function.comp_def] using
    (hd (x + (0:ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 (straight x d)

lemma tangent (hd : Differentiable ℝ U) (hc : ConvexOn ℝ Set.univ U) (x w : Space n) :
    U x + ⟪∇ U x,w-x⟫ ≤ U w := by
  have cv : ConvexOn ℝ Set.univ (fun t : ℝ => U (x + t • (w-x))) := by
    refine ⟨convex_univ,?_⟩
    intro s _ t _ a b ha hb hab
    dsimp only
    rw [show x + (a • s + b • t) • (w-x) =
      a • (x + s • (w-x)) + b • (x + t • (w-x)) by
        rw [smul_add a x,smul_add b x,add_add_add_comm,← add_smul,hab,one_smul,
          smul_smul,smul_smul,add_smul,smul_eq_mul,smul_eq_mul]]
    exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have h := directional hd x (w-x)
  have e := cv.deriv_le_slope (Set.mem_univ _) (Set.mem_univ _) zero_lt_one h.differentiableAt
  rw [h.deriv, slope_def_field] at e
  simp only [one_smul,zero_smul,add_zero,add_sub_cancel,add_sub_cancel_left,sub_zero,div_one] at e
  linarith

theorem monotone (hd : Differentiable ℝ U) (hc : ConvexOn ℝ Set.univ U) (x w : Space n) :
    0 ≤ ⟪∇ U x - ∇ U w,x-w⟫ := by
  have a := tangent hd hc x w
  have b := tangent hd hc w x
  rw [← neg_sub x w,inner_neg_right] at a
  rw [inner_sub_left]
  linarith

theorem implicit_step (hd : Differentiable ℝ U) (x z : Space n) (h : ℝ) (hh : 0 < h)
    (hm : ∀ y, U x + ‖x-z‖^2/(2*h) ≤ U y + ‖y-z‖^2/(2*h)) :
    x = z - h • ∇ U x ∧ U x ≤ U z := by
  have zero (d : Space n) : ⟪h • ∇ U x + (x-z),d⟫ = 0 := by
    have minimum : IsLocalMin (fun t : ℝ => U (x + t • d) + ‖x + t • d - z‖^2/(2*h)) 0 := by
      exact Filter.Eventually.of_forall (fun t => by simpa using hm (x + t • d))
    have eq := minimum.hasDerivAt_eq_zero ((directional hd x d).add
      (((straight x d).sub_const z).norm_sq.div_const (2*h)))
    simp only [zero_smul, add_zero] at eq
    field_simp at eq
    rw [inner_add_left,real_inner_smul_left]
    linarith
  constructor
  · have eq := zero (h • ∇ U x + (x-z))
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at eq
    exact sub_eq_zero.mp (by convert eq using 1; abel)
  · have e := hm z
    simp at e
    exact le_trans (le_add_of_nonneg_right (by positivity)) e

theorem valley (hd : Differentiable ℝ U) (hc : ConvexOn ℝ Set.univ U) (x z : Space n)
    (h : ℝ) (hh : 0 < h)
    (hm : ∀ y, U x + ‖x-z‖^2/(2*h) ≤ U y + ‖y-z‖^2/(2*h)) :
    (∀ w, 0 ≤ ⟪∇ U x - ∇ U w,x-w⟫) ∧ x = z - h • ∇ U x ∧ U x ≤ U z :=
  ⟨monotone hd hc x, implicit_step hd x z h hh hm⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Gradient

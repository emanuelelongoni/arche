import Arche.Lessons.RiemannIntegral.Fundamental

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo1.Roads
noncomputable section

open Set Arche.Lessons.RiemannIntegral
open Arche.Lessons.RiemannIntegral.Defs Arche.Lessons.RiemannIntegral.Fundamental

variable {F G f : ℝ → ℝ} {a b : ℝ}

private theorem change_eq (h : Integrable f a b)
    (p : Primitive F f a b) (x : ℝ) (hx : x ∈ Icc a b) :
    area f a x = F x - F a := by
  rcases hx.1.eq_or_lt with rfl|e
  · simp [area]
  exact second (prefixInt h e hx.2) F fun t ht =>
    (p t (Icc_subset_Icc le_rfl hx.2 ht)).mono (Icc_subset_Icc le_rfl hx.2)

theorem same_slope (h : Integrable f 0 1) (p : Primitive F f 0 1) (q : Primitive G f 0 1) :
    integral f 0 1 = F 1 - F 0 ∧ integral f 0 1 = G 1 - G 0 ∧
    F 1 - G 1 = F 0 - G 0 ∧ ∀ x ∈ Icc (0:ℝ) 1, F x - G x = F 0 - G 0 := by
  have P := second h F p
  have Q := second h G q
  refine ⟨P,Q,by linarith,fun x hx => ?_⟩
  linarith [change_eq h p x hx,change_eq h q x hx]

/-- The continuity premise in FTC I is missing somewhere. This is a
gap in that argument, not a counterexample to its derivative conclusion.
Using FTC II separately on each initial interval restores the conclusion. -/
theorem which_proof (ab : a < b) (h : Integrable f a b) (p : Primitive F f a b)
    (bad : ¬ ContinuousOn f (Icc a b)) :
    (∀ x ∈ Icc a b, x = a ∨ Integrable f a x) ∧
    ContinuousOn (area f a) (Icc a b) ∧
    (∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x →
      HasDerivWithinAt (area f a) (f x) (Icc a b) x) ∧
    (∃ x ∈ Icc a b, ¬ ContinuousWithinAt f (Icc a b) x) ∧
    (∀ H : ℝ → ℝ, Primitive H (fun _ => 0) a b → ∀ x ∈ Icc a b, H x = H a) ∧
    (∀ x ∈ Icc a b, area f a x = F x - F a) ∧ Primitive (area f a) f a b := by
  refine ⟨?_,(first h).1,(first h).2,?_,?_,change_eq h p,?_⟩
  · intro x hx
    exact hx.1.eq_or_lt.imp Eq.symm fun e => prefixInt h e hx.2
  · unfold ContinuousOn at bad
    push Not at bad
    exact bad
  · intro H d
    exact constant_of_derivWithin_zero
      (fun t ht => (d t ht).differentiableWithinAt)
      (fun t ht => (d t (Ico_subset_Icc_self ht)).derivWithin
        (uniqueDiffOn_Icc ab t (Ico_subset_Icc_self ht)))
  · intro x hx
    exact ((p x hx).sub_const (F a)).congr (change_eq h p) (change_eq h p x hx)

end
end Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo1.Roads

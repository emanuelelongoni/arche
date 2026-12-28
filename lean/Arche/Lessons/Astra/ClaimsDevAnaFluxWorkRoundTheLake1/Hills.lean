import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake1.Hills

open Real Set

/-- Both coordinate derivatives at every point of the plane. -/
def Slope (f p q : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, HasDerivAt (fun t => f t y) (p x y) x ∧ HasDerivAt (f x) (q x y) y

private lemma along (f : ℝ → ℝ) (c t : ℝ) (h : ∀ x, HasDerivAt f c x) :
    f t - f 0 = t * c := by
  have d : ∀ x ∈ uIcc (0:ℝ) t, HasDerivAt f ((fun _ => c) x) x := fun x _ => h x
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt d intervalIntegrable_const]
  simp

theorem hills :
    Slope (fun x y => x^2*y + y) (fun x y => 2*x*y) (fun x _ => x^2 + 1) ∧
    Slope (fun x y => sin x + exp y) (fun x _ => cos x) (fun _ y => exp y) ∧
    ¬ ∃ f, Slope f (fun _ y => y^2) (fun x _ => x^2) := by
  refine ⟨fun x y => ⟨?_,?_⟩,fun x y => ⟨?_,?_⟩,?_⟩
  · simpa using ((((hasDerivAt_id' x).pow 2).mul_const y).add_const y)
  · exact ((hasDerivAt_id' y).const_mul (x^2) |>.add (hasDerivAt_id' y)) |>.congr_deriv
      (by ring)
  · exact (hasDerivAt_sin x).add_const (exp y)
  · exact (hasDerivAt_exp y).const_add (sin x)
  · rintro ⟨f,h⟩
    -- On the 2 by 1 rectangle the two routes would give rises of 4 and 2.
    have row (y : ℝ) := along (fun x => f x y) (y^2) 2 fun x => (h x y).1
    have col (x : ℝ) := along (f x) (x^2) 1 fun y => (h x y).2
    linarith [row 0,row 1,col 0,col 2]

theorem radial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H h : ℝ → ℝ) (_hc : ContinuousOn h (Ioi 0))
    (d : ∀ r > 0, HasDerivAt H (h r) r) (x : E) (hx : x ≠ 0) :
    HasFDerivAt (fun z => H ‖z‖) (innerSL ℝ ((h ‖x‖ / ‖x‖) • x)) x := by
  have hn := norm_pos_iff.mpr hx
  have a := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at a
  apply ((d _ hn).comp_hasFDerivAt x a).congr_fderiv
  ext v
  simp
  field_simp

end Arche.Lessons.Astra.ClaimsDevAnaFluxWorkRoundTheLake1.Hills

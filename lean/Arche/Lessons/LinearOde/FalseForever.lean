import Mathlib
namespace Arche.Lessons.LinearOde.FalseForever
open Set

/-- ana.ode.false-forever.witness. The square field from initial value one. -/
theorem blowup : ¬ ∃ x : ℝ → ℝ, x 0 = 1 ∧
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (x t ^ 2) (Ici 0) t := by
  rintro ⟨x, hx, hd⟩
  have diff : DifferentiableOn ℝ x (Ici 0) := fun t ht => (hd t ht).differentiableWithinAt
  have mono := monotoneOn_of_deriv_nonneg (convex_Ici 0) diff.continuousOn
    (diff.mono interior_subset) (fun t ht => by
      rw [((hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
      exact sq_nonneg _)
  have nz (t) (ht : t ∈ Ici (0 : ℝ)) : x t ≠ 0 := by
    have h := mono ((show (0 : ℝ) ∈ Ici 0 by simp)) ht ht
    rw [hx] at h
    linarith
  have recip (t) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivWithinAt (fun s => (x s)⁻¹ + s) 0 (Ici 0) t := by
    have h := ((hd t ht).inv (nz t ht)).add (hasDerivWithinAt_id t (Ici 0))
    rw [neg_div, div_self (pow_ne_zero 2 (nz t ht)), neg_add_cancel] at h
    exact h
  have eq := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := fun s => (x s)⁻¹ + s)
    (fun t ht => (recip t ht).differentiableWithinAt)
    (fun t ht => by
      rw [(recip t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ t ht)]
      ext; simp) (show (1 : ℝ) ∈ Ici 0 by simp) (show (0 : ℝ) ∈ Ici 0 by simp)
  simp [hx, nz 1 (by simp)] at eq

/-- ana.ode.false-forever.witness. The solution before the singular time. -/
theorem localSolution :
    (1 - (0 : ℝ))⁻¹ = 1 ∧ ∀ t ∈ Ico (0 : ℝ) 1,
    HasDerivAt (fun s => (1 - s)⁻¹) (((1 - t)⁻¹)^2) t := by
  refine ⟨by simp, fun t ht => ?_⟩
  have h := ((hasDerivAt_id' t).const_sub 1).inv (sub_ne_zero.mpr ht.2.ne')
  simp only [neg_neg, one_div] at h
  rw [inv_pow]
  exact h

end Arche.Lessons.LinearOde.FalseForever

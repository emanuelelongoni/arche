import Mathlib
open Set Filter MeasureTheory intervalIntegral Real
open scoped Topology
noncomputable section
namespace Arche.Lessons.Variations.Brachistochrone

lemma auxiliary {t : ℝ} (ht : 0 < t) (hp : t < π) : 0 < sin t - t*cos t := by
  let f := fun x : ℝ => sin x - x*cos x
  have mono : StrictMonoOn f (Icc 0 π) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => x*sin x)
      (convex_Icc _ _) (by unfold f; fun_prop)
    · intro x _
      apply HasDerivAt.hasDerivWithinAt
      convert (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x)) using 1
      ring
    · rw [interior_Icc]
      exact fun x hx => mul_pos hx.1 (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  simpa [f] using mono (left_mem_Icc.mpr pi_pos.le) ⟨ht.le,hp.le⟩ ht

def q (t : ℝ) := (t-sin t)/(1-cos t)

lemma denom {t : ℝ} (h : t ∈ Ioo 0 (2*π)) : 0 < 1-cos t := by
  have s := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith [h.1])
    (show t/2 < π by linarith [h.2])
  rw [show t = 2*(t/2) by ring,cos_two_mul]
  nlinarith [sin_sq_add_cos_sq (t/2)]

/-- ana.variations.brachistochrone.proof, step 1. Strict increase of the endpoint ratio. -/
theorem ratio : StrictMonoOn q (Ioo 0 (2*π)) := by
  have d (t : ℝ) (h : t ∈ Ioo 0 (2*π)) :
      HasDerivAt q ((2-2*cos t-t*sin t)/(1-cos t)^2) t := by
    unfold q
    convert ((hasDerivAt_id' t).sub (hasDerivAt_sin t)).div
      ((hasDerivAt_cos t).const_sub 1) (denom h).ne' using 1
    simp only [Pi.sub_apply]
    congr 1
    linear_combination -(sin_sq_add_cos_sq t)
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => (2-2*cos t-t*sin t)/(1-cos t)^2)
    (convex_Ioo _ _) (fun t h => (d t h).continuousAt.continuousWithinAt)
    (fun t h => (d t (interior_subset h)).hasDerivWithinAt)
  intro t ht
  have h := interior_subset ht
  apply div_pos _ (pow_pos (denom h) _)
  have l : 0 < t/2 := by linarith [h.1]
  have r : t/2 < π := by linarith [h.2]
  have factor : 2-2*cos t-t*sin t = 4*sin (t/2)*(sin (t/2)-t/2*cos (t/2)) := by
    rw [show t = 2*(t/2) by ring,cos_two_mul,sin_two_mul,show 2*(t/2)/2=t/2 by ring]
    linear_combination -4 * sin_sq_add_cos_sq (t/2)
  rw [factor]
  exact mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi l r)) (auxiliary l r)
end Arche.Lessons.Variations.Brachistochrone

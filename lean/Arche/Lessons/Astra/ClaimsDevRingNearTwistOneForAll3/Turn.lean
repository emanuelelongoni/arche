import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll3.Turn

open Real Set

theorem certificate :
    ¬ ∃ w : ℝ → ℝ × ℝ, Continuous w ∧
      (∀ t, w t ≠ 0 ∧ ∃ a : ℝ, w t = a • (cos (t/2), sin (t/2))) ∧
      ∀ t, w (t + 2*π) = w t := by
  rintro ⟨w,hw,line,period⟩
  -- Recover the signed multiplier by projection onto the moving unit vector.
  let f (t : ℝ) := (w t).1 * cos (t/2) + (w t).2 * sin (t/2)
  have cont : Continuous f := by unfold f; fun_prop
  have nz (t : ℝ) : f t ≠ 0 := by
    obtain ⟨hne,a,e⟩ := line t
    have fa : f t = a := by
      simp only [f,e,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linear_combination a * cos_sq_add_sin_sq (t/2)
    rw [fa]
    intro h
    exact hne (by rw [e,h,zero_smul])
  have p := period 0
  rw [zero_add] at p
  have flip : f (2*π) = -f 0 := by
    simp [f,p,show 2*π/2 = π by ring]
  have le : 0 ≤ 2*π := by positivity
  have hit : 0 ∈ f '' Icc 0 (2*π) := by
    rcases le_total (f 0) 0 with h|h
    · exact intermediate_value_Icc le cont.continuousOn ⟨h,by linarith⟩
    · exact intermediate_value_Icc' le cont.continuousOn ⟨by linarith,h⟩
  obtain ⟨t,_,ht⟩ := hit
  exact nz t ht
end Arche.Lessons.Astra.ClaimsDevRingNearTwistOneForAll3.Turn

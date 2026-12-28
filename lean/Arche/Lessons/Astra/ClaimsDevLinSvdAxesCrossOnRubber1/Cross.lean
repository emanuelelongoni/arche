import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Cross
open Real Matrix

abbrev Plane := Fin 2 → ℝ
def v (t : ℝ) : Plane := ![cos t, sin t]
def w (t : ℝ) := v (t + π/2)
def f (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :=
  (A *ᵥ v t) ⬝ᵥ (A *ᵥ w t)

lemma unit (t : ℝ) : v t ⬝ᵥ v t = 1 := by
  simpa [dotProduct, v, Fin.sum_univ_two, sq] using cos_sq_add_sin_sq t

theorem certificate (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (f A) ∧ (∀ t, f A (t + π/2) = -f A t) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) (π/2), v t ⬝ᵥ v t = 1 ∧ w t ⬝ᵥ w t = 1 ∧
      v t ⬝ᵥ w t = 0 ∧ (A *ᵥ v t) ⬝ᵥ (A *ᵥ w t) = 0 := by
  have hc : Continuous (f A) := by
    unfold f
    simp [mulVec, dotProduct, Fin.sum_univ_two, w, v]
    fun_prop
  have turn (t : ℝ) : f A (t + π/2) = -f A t := by
    have e : w (t + π/2) = -v t := by
      ext i
      fin_cases i <;> simp [v,w,cos_add_pi_div_two,sin_add_pi_div_two]
    unfold f
    rw [e, mulVec_neg, dotProduct_neg, dotProduct_comm]
    rfl
  have en := turn 0
  rw [zero_add] at en
  have hz : (0 : ℝ) ∈ f A '' Set.Icc 0 (π/2) := by
    rcases le_total (f A 0) 0 with h|h
    · exact intermediate_value_Icc (by positivity) hc.continuousOn ⟨h,by linarith⟩
    · exact intermediate_value_Icc' (by positivity) hc.continuousOn ⟨by linarith,h⟩
  obtain ⟨t,ht,eq⟩ := hz
  refine ⟨hc,turn,t,ht,unit t,unit _,?_,eq⟩
  simp [dotProduct, Fin.sum_univ_two,v,w,cos_add_pi_div_two,sin_add_pi_div_two]
  ring

end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber1.Cross

import Mathlib
import Arche.Lessons.Fractals.Projections

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight1.Sums
open Set MeasureTheory Metric Real Arche.Lessons.Fractals.Projections
open scoped Real ENNReal

noncomputable def pair : (ℝ × ℝ) ≃L[ℝ] Plane :=
  (LinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

def sumSet (A B : Set ℝ) (t : ℝ) := {x | ∃ a ∈ A, ∃ b ∈ B, x = a + t * b}

lemma scale (A B : Set ℝ) (θ : ℝ) (hc : cos θ ≠ 0) :
    dimH (p θ '' (pair '' (A ×ˢ B))) = dimH (sumSet A B (tan θ)) := by
  let e : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfUnit (M := ℝ) (Units.mk0 (cos θ) hc)).toContinuousLinearEquiv
  have aux (a b : ℝ) : p θ (pair (a,b)) = e (a + tan θ * b) := by
    change a * cos θ + b * sin θ = cos θ * (a + tan θ * b)
    rw [tan_eq_sin_div_cos]
    field_simp
  suffices p θ '' (pair '' (A ×ˢ B)) = e '' sumSet A B (tan θ) by
    rw [this, e.dimH_image]
  ext x
  constructor
  · rintro ⟨_, ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨a,ha,b,hb,rfl⟩, (aux a b).symm⟩
  · rintro ⟨_, ⟨a,ha,b,hb,rfl⟩, rfl⟩
    exact ⟨_, ⟨(a,b), ⟨ha,hb⟩, rfl⟩, aux a b⟩

lemma angle (t : ℝ) : ∃ θ ∈ Ico (0:ℝ) π, cos θ ≠ 0 ∧ tan θ = t := by
  have pos := cos_arctan_pos t
  have lo := neg_pi_div_two_lt_arctan t
  have hi := arctan_lt_pi_div_two t
  by_cases h : 0 ≤ arctan t
  · exact ⟨_, ⟨h, by linarith [pi_pos]⟩, pos.ne', tan_arctan t⟩
  · exact ⟨arctan t + π, ⟨by linarith [pi_pos], by linarith⟩,
      by rw [cos_add_pi]; exact neg_ne_zero.mpr pos.ne', by rw [tan_add_pi,tan_arctan]⟩

theorem certificate (A B : Set ℝ) (ha : IsClosed A) (hb : IsClosed B)
    (ba : Bornology.IsBounded A) (bb : Bornology.IsBounded B) :
    ∀ᵐ t : ℝ ∂volume, dimH (sumSet A B t) = min (dimH (A ×ˢ B)) 1 := by
  let E := pair '' (A ×ˢ B)
  have hE : IsCompact E := ((isCompact_iff_isClosed_bounded.mpr ⟨ha,ba⟩).prod
    (isCompact_iff_isClosed_bounded.mpr ⟨hb,bb⟩)).image pair.continuous
  let bad := {θ ∈ Ico (0:ℝ) π | cos θ ≠ 0 ∧ dimH (p θ '' E) ≠ min (dimH E) 1}
  have hz : volume bad = 0 := by
    have h := ae_iff.mp (marstrand hE)
    rw [Measure.restrict_apply' measurableSet_Ico] at h
    refine measure_mono_null ?_ h
    intro θ hθ
    exact ⟨hθ.2.2,hθ.1⟩
  have hd : DifferentiableOn ℝ tan bad :=
    fun _ h => (Real.differentiableAt_tan.mpr h.2.1).differentiableWithinAt
  apply ae_iff.mpr
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hz)
  intro t ht
  obtain ⟨θ, hθ, hc, rfl⟩ := angle t
  refine ⟨θ, ⟨hθ,hc,?_⟩,rfl⟩
  unfold E
  rw [scale A B θ hc, pair.dimH_image]
  exact ht

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight1.Sums

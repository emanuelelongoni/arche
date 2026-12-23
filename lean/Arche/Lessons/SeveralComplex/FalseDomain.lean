import Mathlib

open Metric Set
namespace Arche.Lessons.SeveralComplex.FalseDomain

abbrev Space := EuclideanSpace ℂ (Fin 2)
def shell : Set Space := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}

lemma radialImage :
    (fun p : ℝ × Space => p.1 • p.2) '' (Ioo 1 2 ×ˢ sphere (0 : Space) 1) = shell := by
  ext z
  constructor
  · rintro ⟨⟨r,x⟩, ⟨hr,hx⟩, rfl⟩
    have h : ‖x‖ = 1 := by simpa [mem_sphere] using hx
    have hp : 0 ≤ r := le_trans zero_le_one hr.1.le
    simpa [shell, norm_smul, Real.norm_of_nonneg hp, h] using hr
  · rintro ⟨hl,hu⟩
    have hp : 0 < ‖z‖ := lt_trans zero_lt_one hl
    refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨hl,hu⟩, ?_⟩, ?_⟩
    · simp [norm_smul, inv_mul_cancel₀ hp.ne']
    · exact smul_inv_smul₀ hp.ne' z

lemma connected : IsConnected shell := by
  have hd : 1 < Module.finrank ℝ Space := by
    rw [← Module.finrank_mul_finrank ℝ ℂ Space]
    norm_num [Complex.finrank_real_complex]
  have hs := isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank hd)
    (0 : Space) (zero_le_one : (0 : ℝ) ≤ 1)
  have hi : IsConnected (Ioo (1 : ℝ) 2) := isConnected_Ioo (by norm_num)
  rw [← radialImage]
  exact (hi.prod hs).image _ (continuous_fst.smul continuous_snd).continuousOn

/-- ana.several-complex.false-domain.witness, all geometric premises of the
application of Hartogs and strict enlargement by the outer ball. -/
theorem geometry :
    IsOpen shell ∧ IsConnected shell ∧
    IsOpen (ball (0 : Space) 2) ∧ IsConnected (ball (0 : Space) 2) ∧
    IsCompact (closedBall (0 : Space) 1) ∧
    closedBall (0 : Space) 1 ⊆ ball (0 : Space) 2 ∧
    ball (0 : Space) 2 \ closedBall (0 : Space) 1 = shell ∧
    shell ⊂ ball (0 : Space) 2 := by
  have ho : IsOpen shell :=
    continuous_norm.isOpen_preimage (Ioo (1 : ℝ) 2) isOpen_Ioo
  refine ⟨ho, connected, isOpen_ball, isConnected_ball (by norm_num),
    isCompact_closedBall _ _, closedBall_subset_ball (by norm_num), ?_, ?_⟩
  · ext z
    simp [shell, mem_ball, mem_closedBall, and_comm]
  · refine ⟨fun z hz => by simpa [mem_ball] using hz.2, fun h => ?_⟩
    have hz := h (mem_ball_self (by norm_num))
    norm_num [shell] at hz

end Arche.Lessons.SeveralComplex.FalseDomain

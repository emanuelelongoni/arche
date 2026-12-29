import Arche.Lessons.Astra.AnaPiecesComputation2.Shared

namespace Arche.Lessons.Astra.AnaPiecesComputation2.Angles
open Shared Filter InnerProductGeometry
open scoped Topology EuclideanGeometry Real

def Claims : Prop :=
  Tendsto (fun h : ℝ => ∠ (p (-h) 0) (p 0 (h^2)) (p h 0)) (𝓝[>] 0) (𝓝 π) ∧
  Tendsto (fun h : ℝ => ∠ (p (-h) 0) (p 0 (h^3)) (p h 0)) (𝓝[>] 0) (𝓝 π) ∧
  (∀ h d : ℝ, ∠ (p h 0) (p 0 0) (p 0 d) = π / 2) ∧
  Tendsto (fun h : ℝ => ∠ (p 0 0) (p h 0) (p 0 (h^2))) (𝓝[>] 0) (𝓝 0)

private theorem flat (a : ℝ) {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => p a (f h)) (𝓝[>] 0) (𝓝 (p a 0)) := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 2 => ℝ)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_const_nhds
  · exact hf

private theorem left_ne : p (-1) 0 ≠ 0 := by
  intro h
  have := congrArg (fun v : E => v 0) h
  simp [p] at this

private theorem apex {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => ∠ (p (-h) 0) (p 0 (h * f h)) (p h 0)) (𝓝[>] 0) (𝓝 π) := by
  have he : p 1 0 = -p (-1) 0 := by ext i; fin_cases i <;> simp [p]
  have hc := continuousAt_angle (x := (p (-1) 0, p 1 0)) left_ne
    (show p 1 0 ≠ 0 by rw [he]; exact neg_ne_zero.mpr left_ne)
  have ht := hc.tendsto.comp ((flat (-1) hf.neg).prodMk_nhds (flat 1 hf.neg))
  change Tendsto (fun h => angle (p (-1) (-f h)) (p 1 (-f h))) _
    (𝓝 (angle (p (-1) 0) (p 1 0))) at ht
  rw [he, angle_self_neg_of_ne_zero left_ne] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  rw [← angle_smul_smul hh.ne']
  congr 1 <;> ext i <;> fin_cases i <;> simp [p]

theorem certificate : Claims := by
  have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [pow_two] using apex hi
  · simpa only [← pow_succ'] using
      apex (show Tendsto (fun h : ℝ => h^2) (𝓝[>] 0) (𝓝 0) by simpa using hi.pow 2)
  · intro h d
    simp only [EuclideanGeometry.angle, vsub_eq_sub]
    apply (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp
    simp [PiLp.inner_apply, Fin.sum_univ_two, p]
  · have hc := continuousAt_angle (x := (p (-1) 0, p (-1) 0)) left_ne left_ne
    have ht := hc.tendsto.comp
      ((tendsto_const_nhds (x := p (-1) 0)).prodMk_nhds (flat (-1) hi))
    change Tendsto (fun h => angle (p (-1) 0) (p (-1) h)) _
      (𝓝 (angle (p (-1) 0) (p (-1) 0))) at ht
    rw [angle_self left_ne] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [EuclideanGeometry.angle, vsub_eq_sub]
    rw [← angle_smul_smul hh.ne']
    congr 1 <;> ext i <;> fin_cases i <;> simp [p]; ring

end Arche.Lessons.Astra.AnaPiecesComputation2.Angles

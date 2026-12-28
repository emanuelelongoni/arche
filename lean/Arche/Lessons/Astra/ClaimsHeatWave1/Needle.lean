import Mathlib
namespace Arche.Lessons.Astra.ClaimsHeatWave1.Needle
open MeasureTheory Set Real Filter Topology
noncomputable section

open InnerProductSpace Metric
open scoped ComplexConjugate

lemma strict {x : ℂ} {v : ℂ → ℝ} {ε : ℝ} (he : 0 < ε)
    (h : HarmonicAt v x) (hm : ∀ᶠ z in 𝓝 x, v z + ε*‖z‖^2 ≤ v x + ε*‖x‖^2) :
    False := by
  let g := fun z : ℂ => (conj x * z).re
  have hg : HarmonicAt g x := (show AnalyticAt ℂ (fun z => conj x * z) x by
    fun_prop).harmonicAt_re
  let f := fun z => v z + (2*ε)*g z
  have hf : HarmonicAt f x := h.add (hg.const_smul (c := 2*ε))
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (hf.eventually.and hm)
  have hc : HarmonicOnNhd f (closedBall x |r|) := by
    rw [abs_of_pos hr]; exact fun z hz => (sub hz).1
  have bound : circleAverage f x r ≤ f x - ε*r^2 := by
    apply circleAverage_mono_on_of_le_circle
      (hc.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
    intro z hz
    rw [abs_of_pos hr] at hz
    have mx := (sub (sphere_subset_closedBall hz)).2
    have eq := congrArg (fun a : ℝ => a^2) (mem_sphere.mp hz)
    rw [dist_eq_norm] at eq
    have id : ‖z-x‖^2 = ‖z‖^2 + ‖x‖^2 - 2*g z := by
      simp [g, Complex.sq_norm, Complex.normSq_apply]
      ring
    have gx : g x = ‖x‖^2 := by simp [g,Complex.sq_norm,Complex.normSq_apply];ring
    unfold f
    rw [gx]
    nlinarith [congrArg (fun a : ℝ => ε*a) (id.symm.trans eq)]
  rw [hc.circleAverage_eq] at bound
  nlinarith [mul_pos he (sq_pos_of_pos hr)]


end
end Arche.Lessons.Astra.ClaimsHeatWave1.Needle

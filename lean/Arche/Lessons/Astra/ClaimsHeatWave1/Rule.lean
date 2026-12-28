import Arche.Lessons.Astra.ClaimsHeatWave1.Shadow

namespace Arche.Lessons.Astra.ClaimsHeatWave1.Rule
open Complex MeasureTheory Metric Set Filter Shadow InnerProductSpace
open scoped Real ComplexConjugate Topology
noncomputable section

def mean (f : ℂ → ℝ) (z : ℂ) := Real.circleAverage (fun u => f (second z u)) 0 1

lemma avg (g : ℂ → ℝ) : Real.circleAverage g 0 1 =
    (2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, g (w t) := by
  simp [Real.circleAverage_def, circleMap_zero, w]

variable {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1))
include hf

lemma contG {z : ℂ} (hz : ‖z‖ < 1) : Continuous (fun t => f (second z (w t))) := by
  have hw : Continuous w := by unfold w; fun_prop
  apply hf.comp_continuous (f := fun t => second z (w t))
  · unfold second
    exact (continuous_const.sub hw).div (continuous_const.sub (continuous_const.mul hw))
      (fun t => den_ne hz (norm_w t))
  · intro t
    simpa [mem_sphere] using unit hz (norm_w t)

lemma poisson {z : ℂ} (hz : ‖z‖ < 1) :
    mean f z = Real.circleAverage (poissonKernel 0 z • f) 0 1 := by
  let g := fun t => f (second z (w t))
  have hg : Function.Periodic g (2*π) := fun t => by simp only [g, period]
  have hi := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2*π)
    (fun x _ => derivLift hz x) (cont hz).continuousOn (contG hf hz)
  have hs : φ z (2*π) = φ z 0 + 2*π := by simpa using shift z 0
  rw [hs, hg.intervalIntegral_add_eq (φ z 0) 0, zero_add] at hi
  unfold mean
  rw [avg, avg, ← hi]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Function.comp_apply, lift hz, twice hz (norm_w t), Pi.mul_apply,
    smul_eq_mul, kernel (norm_w t), mul_comm]

lemma harmonic : HarmonicOnNhd (mean f) (ball 0 1) := by
  have hg : ContinuousOn (fun ζ => (f ζ : ℂ)) (sphere 0 1) :=
    continuous_ofReal.comp_continuousOn hf
  let F := fun z => Real.circleAverage (fun ζ => herglotzRieszKernel 0 z ζ • (f ζ : ℂ)) 0 1
  have ha : AnalyticOnNhd ℂ F (sphere 0 |(1:ℝ)|)ᶜ :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul (hg.circleIntegrable zero_le_one)
  have out (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : z ∉ sphere 0 |(1:ℝ)| := by
    rw [mem_sphere, abs_one]
    exact (mem_ball.mp hz).ne
  intro z hz
  have h : mean f =ᶠ[𝓝 z] (fun u => (F u).re) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with u hu
    rw [poisson hf (by simpa [mem_ball] using hu : ‖u‖ < 1),
      poissonKernel_eq_re_herglotzRieszKernel]
    exact (re_circleAverage_herglotzRieszKernel_smul (hf.circleIntegrable zero_le_one) (out u hu)).symm
  exact (harmonicAt_congr_nhds h).mpr (ha z (out z hz)).harmonicAt_re

lemma boundary {p : ℂ} (hp : p ∈ sphere (0:ℂ) 1) :
    Tendsto (mean f) (𝓝[ball 0 1] p) (𝓝 (f p)) := by
  have hpn : ‖p‖ = 1 := by simpa [mem_sphere] using hp
  obtain ⟨M, hM⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hf
  have inner : ∀ᶠ z in 𝓝[ball 0 1] p, ‖z‖ < 1 :=
    by filter_upwards [self_mem_nhdsWithin] with z hz; simpa [mem_ball] using hz
  have hn : {t ∈ uIoc 0 (2*π) | w t = p}.Subsingleton := by
    intro a ha b hb
    apply injOn_circleMap_of_abs_sub_le (c := 0) (R := 1) one_ne_zero
      (by simp) ha.1 hb.1
    simpa [circleMap_zero, w] using ha.2.trans hb.2.symm
  have hlim : Tendsto (fun z => ∫ t in 0..2*π, f (second z (w t))) (𝓝[ball 0 1] p)
      (𝓝 (∫ _t in (0:ℝ)..2*π, f p)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · exact inner.mono fun z hz => (contG hf hz).aestronglyMeasurable
    · exact inner.mono fun z hz => Eventually.of_forall fun t _ =>
        hM _ (by simpa [mem_sphere] using unit hz (norm_w t))
    · exact intervalIntegrable_const
    · have he : ∀ᵐ t : ℝ, t ∉ {s ∈ uIoc 0 (2*π) | w s = p} :=
        ae_iff.mpr (by simpa using hn.measure_zero volume)
      filter_upwards [he] with t ht ht'
      have hne : w t - p ≠ 0 := sub_ne_zero.mpr fun h => ht ⟨ht', h⟩
      have hc : ContinuousAt (fun z => z - (P z (w t) : ℂ)*(w t-z)) p := by
        have hP : ContinuousAt (fun z => P z (w t)) p := by
          unfold P
          exact (continuousAt_const.sub (continuousAt_id.norm.pow 2)).div
            ((continuousAt_const.sub continuousAt_id).norm.pow 2)
            (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
        fun_prop
      have htend : Tendsto (fun z => second z (w t)) (𝓝[ball 0 1] p) (𝓝 p) := by
        have heq : (fun z => z - (P z (w t) : ℂ)*(w t-z)) =ᶠ[𝓝[ball 0 1] p]
            (fun z => second z (w t)) := by
          filter_upwards [inner] with z hz
          linear_combination -chord hz (norm_w t)
        have hh := hc.continuousWithinAt (s := ball 0 1) |>.tendsto
        simpa [P, hpn] using hh.congr' heq
      exact (hf p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨htend,
        inner.mono fun z hz => by simpa [mem_sphere] using unit hz (norm_w t)⟩)
  have hπ : 2*π ≠ 0 := by positivity
  unfold mean
  simp_rw [avg]
  simpa [intervalIntegral.integral_const, smul_eq_mul, ← mul_assoc, hπ] using
    hlim.const_mul ((2*π)⁻¹)

theorem certificate :
    HarmonicOnNhd (mean f) (ball 0 1) ∧
      ∃ u : ℂ → ℝ, ContinuousOn u (closedBall 0 1) ∧
        EqOn u (mean f) (ball 0 1) ∧ EqOn u f (sphere 0 1) := by
  classical
  let u := (ball (0:ℂ) 1).piecewise (mean f) f
  have hi : EqOn u (mean f) (ball 0 1) := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have ho : EqOn u f (sphere 0 1) := by
    intro z hz
    exact piecewise_eq_of_notMem _ _ _ (by simp [mem_ball, mem_sphere.mp hz])
  refine ⟨harmonic hf, u, ?_, hi, ho⟩
  have hu : ContinuousOn u (ball 0 1) := (harmonic hf).continuousOn.congr hi
  intro z hz
  by_cases hz' : z ∈ ball (0:ℂ) 1
  · exact (hu.continuousAt (isOpen_ball.mem_nhds hz')).continuousWithinAt
  have hs : z ∈ sphere (0:ℂ) 1 := closedBall_sdiff_ball (x := (0:ℂ)) (ε := 1) ▸
    (show z ∈ closedBall (0:ℂ) 1 \ ball 0 1 from ⟨hz, hz'⟩)
  have he : closedBall (0:ℂ) 1 = ball 0 1 ∪ sphere 0 1 := by
    ext y
    simp only [mem_closedBall, mem_union, mem_ball, mem_sphere, le_iff_lt_or_eq]
  rw [he, continuousWithinAt_union]
  refine ⟨?_, (hf.congr ho) z hs⟩
  rw [ContinuousWithinAt, ho hs]
  exact (boundary hf hs).congr' (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hi hy).symm)

end
end Arche.Lessons.Astra.ClaimsHeatWave1.Rule

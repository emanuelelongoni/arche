import Arche.Lessons.Pde.Square

open Complex Metric Set Filter InnerProductSpace
open scoped Topology
open Arche.Lessons.Pde.Square
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates1.Harmonic

def square := Icc (0:ℝ) 1 ×ℂ Icc 0 1
def midpoint : ℂ := ⟨1/2,1/2⟩

theorem m1 (u : ℂ → ℝ) (hc : ContinuousOn u square)
    (hu : HarmonicOnNhd u (interior square))
    (hb : ∀ z ∈ frontier square, u z + u (turn midpoint z) +
      u (turn midpoint (turn midpoint z)) +
      u (turn midpoint (turn midpoint (turn midpoint z))) = 100) :
    u midpoint = 25 := by
  apply centre square midpoint (isCompact_Icc.reProdIm isCompact_Icc) _ _ u hc hu hb
  · change (1/2:ℝ) ∈ Icc (0:ℝ) 1 ∧ (1/2:ℝ) ∈ Icc (0:ℝ) 1
    norm_num
  · intro z hz
    change z.re ∈ Icc (0:ℝ) 1 ∧ z.im ∈ Icc (0:ℝ) 1 at hz
    change (turn midpoint z).re ∈ Icc (0:ℝ) 1 ∧ (turn midpoint z).im ∈ Icc (0:ℝ) 1
    simp [turn,midpoint] at *
    grind

def punctured := closedBall (0:ℂ) 1 \ {0}

theorem m5 (u : ℂ → ℝ) (hc : ContinuousOn u punctured)
    (hu : HarmonicOnNhd u (ball 0 1 \ {0}))
    (hb : ∀ z ∈ punctured, u z ≤ 1) (hz : ∀ z ∈ sphere (0:ℂ) 1, u z = 0) :
    ∀ z ∈ punctured, u z ≤ 0 := by
  intro z h
  have ht : Tendsto (fun ε : ℝ => ε * -Real.log ‖z‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const (-Real.log ‖z‖)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  let r := min ‖z‖ (Real.exp (-1 / ε))
  have hr : 0 < r := lt_min (norm_pos_iff.mpr h.2) (Real.exp_pos _)
  let K := closedBall (0:ℂ) 1 ∩ {w | r ≤ ‖w‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hn (w : ℂ) (hw : w ∈ K) : 0 < ‖w‖ := hr.trans_le hw.2
  have hs : K ⊆ punctured := fun w hw => ⟨hw.1, norm_pos_iff.mp (hn w hw)⟩
  let v := fun w : ℂ => u w - ε * -Real.log ‖w‖
  have hv : ContinuousOn v K := (hc.mono hs).sub (continuousOn_const.mul
    (continuous_norm.continuousOn.log (fun w hw => (hn w hw).ne')).neg)
  apply sub_nonpos.mp
  refine maximum hk hv ?_ z ⟨h.1,show r ≤ ‖z‖ from min_le_left _ _⟩
  intro w hw hpos
  change 0 < u w - ε * -Real.log ‖w‖ at hpos
  have ho : ‖w‖ < 1 := by
    have hle : ‖w‖ ≤ 1 := by simpa using hw.1
    exact hle.lt_of_ne fun he => by
      have hzero := hz w (mem_sphere_zero_iff_norm.mpr he)
      simp [hzero,he] at hpos
  have hi : r < ‖w‖ := by
    by_contra! he
    have hlog := Real.log_le_log (hn w hw) (he.trans (min_le_right _ _))
    rw [Real.log_exp] at hlog
    have haux := (le_div_iff₀ hp).mp hlog
    linarith [hb w (hs hw)]
  constructor
  · filter_upwards [continuous_norm.continuousAt.eventually (Ioo_mem_nhds hi ho)]
      with x hx
    exact ⟨by simpa using hx.2.le,hx.1.le⟩
  · have ne := norm_pos_iff.mp (hn w hw)
    have hh : HarmonicAt (fun x : ℂ => Real.log ‖x‖) w :=
      (analyticAt_id : AnalyticAt ℂ (fun x : ℂ => x) w).harmonicAt_log_norm ne
    exact (hu w ⟨by simpa using ho,ne⟩).sub (hh.neg.const_smul (c := ε))

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates1.Harmonic
end

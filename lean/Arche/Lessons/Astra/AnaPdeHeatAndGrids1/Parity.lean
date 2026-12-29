import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Series

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Parity
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Tail


variable {n k j : ℕ} {a c B r s t z : ℝ} {m l : ℝ → ℝ}

/-- After removing the common factor z^(2k+1), one series is
even in z and the other is odd. The latter is the derivative term,
computed by differentiating the kernel before expanding it. -/
def combo (B c : ℝ) (k : ℕ) (f g : ℝ → ℝ) (z : ℝ) :=
  profile B k g (z^2) - c * (2*(k:ℝ)+1) * z * profile B (k+1) f (z^2)

theorem argument (_hb : 0 < B) (hz : z ∈ ball (0:ℝ) (1/B)) :
    |z^2| < 1 / B^2 := by
  rw [mem_ball_zero_iff,Real.norm_eq_abs] at hz
  rw [abs_pow,← one_pow 2,← div_pow]
  exact pow_lt_pow_left₀ hz (abs_nonneg _) (by decide)

theorem regular (hb : 0 < B) (c : ℝ) (k : ℕ) (u : Continuous m) (v : Continuous l) :
    AnalyticOnNhd ℝ (combo B c k m l) (ball (0:ℝ) (1/B)) := by
  intro z hz
  have g : AnalyticAt ℝ (fun y : ℝ => y^2) z := analyticAt_id.pow _
  exact ((Series.analytic hb v k (argument hb hz)).comp (f := fun y : ℝ => y^2) g).sub
    ((analyticAt_const.mul analyticAt_id).mul ((Series.analytic hb u (k+1) (argument hb hz)).comp (f := fun y : ℝ => y^2) g))

theorem cancel (hb : 0 < B) (hc : 0 < c) (k : ℕ) (u : Continuous m) (v : Continuous l)
    (hz : z ∈ ball (0:ℝ) (1/B)) (quiet : combo B c k m l =ᶠ[𝓝 z] 0) :
    (∀ j, moment B m j = 0) ∧ (∀ j, moment B l j = 0) := by
  have both := (regular hb c k u v).eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 0) (fun _ _ => analyticAt_const) (convex_ball _ _).isPreconnected hz quiet
  have all : ∀ᶠ y in 𝓝[>] (0:ℝ), profile B (k+1) m y = 0 ∧ profile B k l y = 0 := by
    have d : 0 < 1 / B^2 := by positivity
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds d)]
      with y (hy : 0 < y) (sm : y < 1 / B^2)
    have sr : Real.sqrt y < 1/B := by
      rw [Real.sqrt_lt' (by positivity),div_pow,one_pow]
      exact sm
    have sq := Real.sqrt_pos.mpr hy
    have p := both (show Real.sqrt y ∈ ball (0:ℝ) (1/B) by simpa [abs_of_pos sq] using sr)
    have q := both (show -Real.sqrt y ∈ ball (0:ℝ) (1/B) by simpa [abs_of_pos sq] using sr)
    simp only [combo,neg_sq,Real.sq_sqrt hy.le] at p q
    have zero : c*(2*(k:ℝ)+1)*Real.sqrt y * profile B (k+1) m y = 0 := by linarith
    exact ⟨(mul_eq_zero.mp zero).resolve_left (by positivity),by linarith⟩
  exact ⟨Series.vanish hb u _ (all.mono fun _ h => h.1),
    Series.vanish hb v _ (all.mono fun _ h => h.2)⟩
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Parity


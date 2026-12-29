import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Sector

/-! The two chain rules and bounds for Φ(z^α) near the corner. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.PowerBounds

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared Sector
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {α : ℝ} {z : ℂ} {Φ : ℂ → ℂ}

def dp (α : ℝ) (z : ℂ) : ℂ := (α : ℂ) * power (α-1) z

lemma dp_norm (α : ℝ) (z : ℂ) : ‖dp α z‖ = |α| * ‖z‖ ^ (α-1) := by
  rw [dp, norm_mul, pow_norm, Complex.norm_real, Real.norm_eq_abs]

lemma dp_deriv (s : z ∈ Complex.slitPlane) :
    HasDerivAt (dp α) ((α : ℂ) * dp (α-1) z) z :=
  (pow_deriv s (α-1)).const_mul _

lemma first (s : z ∈ Complex.slitPlane) (a : AnalyticAt ℂ Φ (power α z)) :
    deriv (Φ ∘ power α) z = deriv Φ (power α z) * dp α z :=
  (a.differentiableAt.hasDerivAt.comp z (pow_deriv s α)).deriv

lemma second (s : z ∈ Complex.slitPlane) (a : AnalyticAt ℂ Φ (power α z)) :
    deriv (deriv (Φ ∘ power α)) z =
      deriv (deriv Φ) (power α z) * dp α z * dp α z +
      deriv Φ (power α z) * (α * dp (α-1) z) := by
  have b : deriv (Φ ∘ power α) =ᶠ[𝓝 z] (fun y => deriv Φ (power α y) * dp α y) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds s,
      (pow_analytic s α).continuousAt.eventually a.eventually_analyticAt] with w h t
    exact first h t
  rw [b.deriv_eq]
  exact ((a.deriv.differentiableAt.hasDerivAt.comp z (pow_deriv s α)).mul (dp_deriv s)).deriv

lemma first_le (s : z ∈ Complex.slitPlane) (a : AnalyticAt ℂ Φ (power α z)) {M : ℝ}
    (m : ‖deriv Φ (power α z)‖ ≤ M) :
    ‖deriv (Φ ∘ power α) z‖ ≤ M * |α| * ‖z‖ ^ (α-1) := by
  rw [first s a, norm_mul, dp_norm, ← mul_assoc]
  gcongr

lemma second_le (s : z ∈ Complex.slitPlane) (a : AnalyticAt ℂ Φ (power α z))
    (p : 0 < α) (h : ‖z‖ ≤ 1) {M : ℝ} (m : ‖deriv Φ (power α z)‖ ≤ M)
    (n : ‖deriv (deriv Φ) (power α z)‖ ≤ M) :
    ‖deriv (deriv (Φ ∘ power α)) z‖ ≤
      (M * |α| ^ 2 + M * |α| * |α-1|) * ‖z‖ ^ (α-2) := by
  have m0 := (norm_nonneg _).trans m
  have d : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.mem_slitPlane_iff_arg.mp s).2
  have t : ‖z‖ ^ (α-1) * ‖z‖ ^ (α-1) ≤ ‖z‖ ^ (α-2) := by
    rw [← Real.rpow_add d, show α - 1 + (α - 1) = α + (α - 2) by ring, Real.rpow_add d]
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one d.le h p.le)
  rw [second s a, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp only [norm_mul, dp_norm]
    calc
      _ = ‖deriv (deriv Φ) (power α z)‖ * |α| ^ 2 *
          (‖z‖ ^ (α-1) * ‖z‖ ^ (α-1)) := by ring
      _ ≤ _ := by gcongr
  · simp only [norm_mul, dp_norm, Complex.norm_real, Real.norm_eq_abs]
    rw [show α - 1 - 1 = α - 2 by ring]
    calc
      _ = ‖deriv Φ (power α z)‖ * |α| * |α-1| * ‖z‖ ^ (α-2) := by ring
      _ ≤ _ := by gcongr

/-- Uniform constants near 0. -/
theorem power_estimate (a : AnalyticAt ℂ Φ 0) (p : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℂ in 𝓝 0, z ∈ sector α →
      AnalyticAt ℂ (Φ ∘ power α) z ∧
      ‖deriv (Φ ∘ power α) z‖ ≤ C * ‖z‖ ^ (α-1) ∧
      ‖deriv (deriv (Φ ∘ power α)) z‖ ≤ C * ‖z‖ ^ (α-2) := by
  let M := ‖deriv Φ 0‖ + ‖deriv (deriv Φ) 0‖ + 1
  have m : 0 < M := by unfold M; positivity
  have p' : 0 < α := by linarith
  have lim : Tendsto (power α) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [pow_norm]
    simpa [Real.zero_rpow p'.ne'] using
      ((continuous_norm.continuousAt (x := (0 : ℂ))).rpow_const (Or.inr p'.le)).tendsto
  refine ⟨M * |α| + (M * |α| ^ 2 + M * |α| * |α-1|) + 1, by positivity, ?_⟩
  have h1 : ‖deriv Φ 0‖ < M := by unfold M; linarith [norm_nonneg (deriv (deriv Φ) 0)]
  have h2 : ‖deriv (deriv Φ) 0‖ < M := by unfold M; linarith [norm_nonneg (deriv Φ 0)]
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, lim.eventually a.eventually_analyticAt,
    lim.eventually (a.deriv.continuousAt.norm.eventually (gt_mem_nhds h1)),
    lim.eventually (a.deriv.deriv.continuousAt.norm.eventually (gt_mem_nhds h2))] with z b e l k hz
  have s := sector_slit p hz
  have i : ‖deriv Φ (power α z)‖ ≤ M := le_of_lt l
  have j : ‖deriv (deriv Φ) (power α z)‖ ≤ M := le_of_lt k
  refine ⟨e.comp (pow_analytic s α), (first_le s e i).trans ?_,
    (second_le s e p' (mem_ball_zero_iff.mp b).le i j).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by
      linarith [show 0 ≤ M * |α| ^ 2 + M * |α| * |α-1| by positivity]) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ M * |α| by positivity]) (by positivity)

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.PowerBounds

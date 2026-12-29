import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Existence
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Cone
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Recover
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Limit
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Small
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Early

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Waves
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Space Arche.Lessons.Astra.AnaPdeHeatAndGrids1.CompactInt
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Surface Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Flux
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.SpaceOp Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Darboux Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear Arche.Lessons.Astra.AnaPdeHeatAndGrids1.TestPowers
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Kernel


/-- The singular endpoint is integrable. The same change of variables
applied to the bare kernel gives a nonzero integral, π/2. -/
theorem integrable {n : ℕ} {h : E n → ℝ} (u : ContDiff ℝ ∞ h)
    (x : E n) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun s => s^(n-1)*mean h x s / Real.sqrt (r^2-s^2)) volume 0 r := by
  have b : IntervalIntegrable (fun s => 1 / Real.sqrt (r^2-s^2)) volume 0 r := by
    by_contra z
    have d := Formula.sin_subst 0 (fun _ => 1) hr
    simp only [pow_zero,mul_one,one_mul,mix,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le Real.pi_div_two_pos.le] at d
    rw [intervalIntegral.integral_undef z,intervalIntegral.integral_const] at d
    exact Real.pi_div_two_pos.ne (by simpa using d)
  have f : Continuous (fun s => s^(n-1)*mean h x s) :=
    (continuous_id.pow _).mul (sliceT (smMean u) x).continuous
  simpa only [← mul_div_assoc,mul_one] using b.continuousOn_mul f.continuousOn

/-- The first dimensions, including the sign of a nonzero push in four. -/
def FirstDimensions (c : ℝ) : Prop :=
  (∀ (g : E 3 → ℝ) x t, W c g x t = t * mean g x (c*t)) ∧
  (∀ (g : E 5 → ℝ) x t, W c g x t =
      t * mean g x (c*t) + c*t^2/3 * deriv (mean g x) (c*t)) ∧
  (∀ (g : E 2 → ℝ), ContDiff ℝ ∞ g → ∀ x t, 0 ≤ t → W c g x t = 1/c *
      ∫ s in (0:ℝ)..c*t, s*mean g x s / Real.sqrt (c^2*t^2-s^2)) ∧
  (∀ (g : E 4 → ℝ) R, ContDiff ℝ ∞ g → Supported R g → (∀ y, 0 ≤ g y) →
    g ≠ (fun _ => 0) → ∀ x t, ‖x‖+R < c*t → wave c (fun _ => 0) g x t < 0)

/-- Waves in spaces of every dimension. All fields are defined on
ambient Euclidean space and time. The solution conditions, including
the derivatives at time zero, and equality of solutions concern only
the closed half-space. W is a smooth extension of the specified formula. -/
theorem certificate {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) (f g : E n → ℝ)
    (u : ContDiff ℝ ∞ f) (v : ContDiff ℝ ∞ g) :
    (∀ h : E n → ℝ, ContDiff ℝ ∞ h → Smooth (W c h) ∧
      ∀ x, W c h x 0 = 0 ∧
        (∀ r, 0 < r → IntervalIntegrable (fun s => s^(n-1)*mean h x s / Real.sqrt (r^2-s^2)) volume 0 r) ∧
        ∀ t, 0 < t → W c h x t = formula c h x t) ∧
    Solution c f g (wave c f g) ∧
    (∀ U, Solution c f g U → ∀ x t, 0 ≤ t → U x t = wave c f g x t) ∧
    (∀ R, Supported R f → Supported R g → ∀ x,
      (Odd n → ∀ t, ‖x‖+R < c*t → wave c f g x t = 0) ∧
      (Even n → ∀ t₁ t₂, t₁ < t₂ → ‖x‖+R ≤ c*t₁ →
        (∀ t ∈ Ioo t₁ t₂, wave c f g x t = 0) → ∀ t, 0 ≤ t → wave c f g x t = 0) ∧
      (Even n → f = (fun _ => 0) → (∀ y, 0 ≤ g y) → g ≠ (fun _ => 0) →
        (∀ t, ‖x‖+R < c*t → 0 < (-1:ℝ)^N n * wave c f g x t) ∧
        ∃ a : ℝ, a ≠ 0 ∧ Tendsto (fun t => t^(n-1) * wave c f g x t) atTop (𝓝 a))) ∧
    (Even n → ∃ (h : E n → ℝ) (x : E n), ContDiff ℝ ∞ h ∧ Supported 1 h ∧ ‖x‖ = 3 ∧
      (∀ t, 0 < t → c*t < 1 → wave c (fun _ => 0) h x t = 0) ∧
      (∀ t, 4 < c*t → wave c (fun _ => 0) h x t ≠ 0)) ∧
    ((∀ y, g (-y) = -g y) → ∀ t, wave c (fun _ => 0) g 0 t = 0) ∧
    FirstDimensions c := by
  let _ : NeZero n := ⟨by omega⟩
  have sol := Existence.existence hn hc u v
  refine ⟨fun _ h => ⟨smW c h,fun x => ⟨W0 hn c h x,fun _ => integrable h x,
    fun _ => formulaW hn hc h x⟩⟩,
    sol,fun _ s x _ => Cone.unique hc s sol x,?_,
    fun e => Early.gap hn (Nat.not_odd_iff_even.mpr e) hc,Early.antisymmetric c v,
    Small.three hc,Small.five hc,fun _ h x _ => Small.two hc h x,
    fun _ _ h p q nz x _ => Small.four hc h p q nz x⟩
  intro R p d x
  refine ⟨fun o _ => Recover.odd_silence hn o hc u v p d x,?_,?_⟩
  · intro e a b lt lo quiet t _
    exact Recover.silence hn (Nat.not_odd_iff_even.mpr e) hc u v p d lt lo quiet t
  · intro e hf h nz
    rw [hf]
    exact Limit.late_push hn (Nat.not_odd_iff_even.mpr e) hc v d h nz x
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Waves


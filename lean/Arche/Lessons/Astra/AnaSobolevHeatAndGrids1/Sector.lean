import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Shared
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.Basic

/-! Step 2. Open the sector about the positive real axis onto the right half-disc. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Sector

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000
open Real (pi_pos)


def disc (R : ℝ) : Set ℂ := ball 0 R \ {0}
def half (R : ℝ) : Set ℂ := {z ∈ disc R | 0 < z.re}
def halfCl (R : ℝ) : Set ℂ := {z ∈ disc R | 0 ≤ z.re}
def wedge (α R : ℝ) : Set ℂ := sector α ∩ ball 0 R
def power (α : ℝ) (z : ℂ) : ℂ := z ^ (α : ℂ)

variable {α R : ℝ} {z : ℂ}

lemma disc_open (R : ℝ) : IsOpen (disc R) := isOpen_ball.sdiff isClosed_singleton
lemma half_open (R : ℝ) : IsOpen (half R) :=
  (disc_open R).inter (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re)

lemma pow_nz (α : ℝ) (h : z ≠ 0) : power α z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl h)

lemma pow_norm (α : ℝ) (z : ℂ) : ‖power α z‖ = ‖z‖ ^ α := Complex.norm_cpow_real _ _

lemma pow_deriv (h : z ∈ Complex.slitPlane) (α : ℝ) :
    HasDerivAt (power α) ((α : ℂ) * power (α - 1) z) z := by
  simp only [power, Complex.ofReal_sub, Complex.ofReal_one]
  exact (Complex.hasStrictDerivAt_cpow_const h).hasDerivAt

lemma pow_analytic (h : z ∈ Complex.slitPlane) (α : ℝ) : AnalyticAt ℂ (power α) z :=
  (show DifferentiableOn ℂ (power α) Complex.slitPlane from fun _ hz =>
    (pow_deriv hz α).differentiableAt.differentiableWithinAt).analyticAt
    (Complex.isOpen_slitPlane.mem_nhds h)

lemma slit (h : z ≠ 0) (a : |z.arg| ≤ Real.pi/2) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith [le_abs_self z.arg, pi_pos], h⟩

lemma sector_slit (a : 1 < α) (h : z ∈ sector α) : z ∈ Complex.slitPlane := by
  refine slit h.1 (h.2.le.trans ?_)
  exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith)

lemma sector_open (a : 1 < α) : IsOpen (sector α) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z h
  have v := (Complex.continuousAt_arg (sector_slit a h)).abs.eventually (gt_mem_nhds h.2)
  have nz : ∀ᶠ w in 𝓝 z, w ≠ 0 := isOpen_ne.mem_nhds h.1
  exact nz.and v

lemma half_slit (h : z ∈ halfCl R) : z ∈ Complex.slitPlane :=
  slit h.1.2 (Complex.abs_arg_le_pi_div_two_iff.mpr h.2)

lemma log_power (h : z ≠ 0) (a : |z.arg * α| ≤ Real.pi / 2) :
    Complex.log (power α z) = Complex.log z * α := by
  rw [power, Complex.cpow_def_of_ne_zero h]
  have e : (Complex.log z * α).im = z.arg * α := by simp [Complex.log_im]
  apply Complex.log_exp <;> rw [e] <;> linarith [abs_le.mp a, pi_pos]

lemma arg_power (h : z ≠ 0) (a : |z.arg * α| ≤ Real.pi / 2) :
    (power α z).arg = z.arg * α := by
  rw [← Complex.log_im, log_power h a]
  simp [Complex.log_im]

lemma pow_cancel {β : ℝ} (h : z ≠ 0) (a : |z.arg * α| ≤ Real.pi / 2) (t : α * β = 1) :
    power β (power α z) = z := by
  change (power α z) ^ (β : ℂ) = z
  rw [ Complex.cpow_def_of_ne_zero (pow_nz _ h), log_power h a,
    mul_assoc, ← Complex.ofReal_mul, t, Complex.ofReal_one, mul_one, Complex.exp_log h]

lemma narrow (a : 1 < α) (h : z ∈ sector α) : |z.arg * α| < Real.pi / 2 := by
  have a0 : 0 < α := by linarith
  rw [abs_mul, abs_of_pos a0, ← lt_div_iff₀ a0, div_div]
  exact h.2

lemma shrink (a : 1 < α) (h : 0 ≤ z.re) : |z.arg * α⁻¹| ≤ Real.pi / 2 := by
  have a0 : 0 < α := by linarith
  rw [abs_mul, abs_of_pos (inv_pos.mpr a0), ← div_eq_mul_inv]
  exact (div_le_self (abs_nonneg _) a.le).trans (Complex.abs_arg_le_pi_div_two_iff.mpr h)

lemma widen (a : 1 < α) (h : z ∈ wedge α R) : power α z ∈ half (R ^ α) := by
  have t := narrow a h.1
  have hR := mem_ball_zero_iff.mp h.2
  have n := pow_nz α h.1.1
  refine ⟨⟨mem_ball_zero_iff.mpr ?_, n⟩, ?_⟩
  · rw [pow_norm]
    exact Real.rpow_lt_rpow (norm_nonneg _) hR (by linarith)
  · apply (Complex.abs_arg_lt_pi_div_two_iff.mp _).resolve_right n
    rwa [arg_power h.1.1 t.le]

lemma narrow_rad (a : 1 < α) (r : 0 < R) (h : z ∈ disc (R ^ α)) :
    power α⁻¹ z ∈ ball 0 R := by
  have a0 : 0 < α := by linarith
  rw [mem_ball_zero_iff, pow_norm]
  exact (Real.rpow_lt_rpow (norm_nonneg _) (mem_ball_zero_iff.mp h.1)
    (inv_pos.mpr a0)).trans_eq (Real.rpow_rpow_inv r.le a0.ne')

lemma narrow_iff (a : 1 < α) (h : z ∈ halfCl R) :
    power α⁻¹ z ∈ sector α ↔ 0 < z.re := by
  have a0 : 0 < α := by linarith
  have e : z ≠ 0 := h.1.2
  change power α⁻¹ z ≠ 0 ∧ |(power α⁻¹ z).arg| < _ ↔ _
  rw [and_iff_right (pow_nz _ e), arg_power e (shrink a h.2),
    abs_mul, abs_of_pos (inv_pos.mpr a0), ← div_eq_mul_inv, ← div_div,
    div_lt_div_iff_of_pos_right a0, Complex.abs_arg_lt_pi_div_two_iff, or_iff_left e]

lemma back (a : 1 < α) (r : 0 < R) (h : z ∈ half (R ^ α)) :
    power α⁻¹ z ∈ wedge α R :=
  ⟨(narrow_iff a (show z ∈ halfCl (R ^ α) from ⟨h.1,h.2.le⟩)).mpr h.2,
    narrow_rad a r h.1⟩

lemma after (a : 1 < α) (h : z ∈ halfCl R) : power α (power α⁻¹ z) = z :=
  pow_cancel h.1.2 (shrink a h.2) (inv_mul_cancel₀ (by linarith))

lemma before (a : 1 < α) (h : z ∈ sector α) : power α⁻¹ (power α z) = z :=
  pow_cancel h.1 (narrow a h).le (mul_inv_cancel₀ (by linarith))

lemma back_inj (a : 1 < α) (R : ℝ) : InjOn (power α⁻¹) (half R) :=
  (show LeftInvOn (power α) (power α⁻¹) (half R) from
    fun _ h => after a (show _ ∈ halfCl R from ⟨h.1,h.2.le⟩)).injOn

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Sector

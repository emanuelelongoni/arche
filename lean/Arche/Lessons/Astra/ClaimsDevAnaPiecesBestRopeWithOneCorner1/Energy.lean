import Mathlib
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Energy
set_option autoImplicit false

private abbrev μ : Measure ℝ := volume.restrict (Ioo 0 1)

/-- The one-dimensional H¹₀ space, using the absolutely continuous
representative of each class and its almost-everywhere derivative. -/
def H01 : Set (ℝ → ℝ) :=
  {v | AbsolutelyContinuousOnInterval v 0 1 ∧ v 0 = 0 ∧ v 1 = 0 ∧ MemLp (deriv v) 2 μ}

def energy (f v : ℝ → ℝ) : ℝ :=
  (1/2) * (∫ x, (deriv v x)^2 ∂μ) - ∫ x, f x * v x ∂μ

/-- Weak Dirichlet equation. The integrability condition ensures that the
load pairing is an actual integral for every test function. -/
def WeakSolution (f u : ℝ → ℝ) : Prop :=
  u ∈ H01 ∧ ∀ v ∈ H01, Integrable (fun x => f x * v x) μ ∧
    (∫ x, deriv u x * deriv v x ∂μ) = ∫ x, f x * v x ∂μ

variable {f u v : ℝ → ℝ}

/-- The exact energy excess, with no smoothness assumption on competitors. -/
theorem excess (h : WeakSolution f u) (hv : v ∈ H01) :
    energy f v - energy f u = (1/2) * ∫ x, (deriv v x - deriv u x)^2 ∂μ := by
  have du := h.1.2.2.2
  have dv := hv.2.2.2
  have eq : (∫ x, (deriv v x - deriv u x)^2 ∂μ) =
      (∫ x, (deriv v x)^2 ∂μ) + (∫ x, (deriv u x)^2 ∂μ) -
      2 * ∫ x, deriv u x * deriv v x ∂μ := by
    have cross : Integrable (fun x => deriv u x * deriv v x) μ := du.integrable_mul dv
    rw [← integral_const_mul, ← integral_add dv.integrable_sq du.integrable_sq,
      ← integral_sub (show Integrable (fun x => (deriv v x)^2 + (deriv u x)^2) μ from
        dv.integrable_sq.add du.integrable_sq) (cross.const_mul 2)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have self := (h.2 u h.1).2
  simp_rw [← sq] at self
  unfold energy
  rw [eq, (h.2 v hv).2, ← self]
  ring

theorem weak_minimum (h : WeakSolution f u) : u ∈ H01 ∧ IsMinOn (energy f) H01 u := by
  refine ⟨h.1, ?_⟩
  intro v hv
  change energy f u ≤ energy f v
  apply sub_nonneg.mp
  rw [excess h hv]
  exact mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _))

private theorem integral_open (g : ℝ → ℝ) : (∫ x in (0:ℝ)..1, g x) = ∫ x, g x ∂μ := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold μ
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]

/-- Classically or almost everywhere, a slope s with s' = -f gives the
weak equation by integration by parts. -/
theorem weak_of_slope {s : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 1)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hs : AbsolutelyContinuousOnInterval s 0 1)
    (hdu : s =ᵐ[μ] deriv u) (hds : deriv s =ᵐ[μ] fun x => -f x) :
    WeakSolution f u := by
  have sc : ContinuousOn s (Icc 0 1) := by simpa [uIcc_of_le zero_le_one] using hs.continuousOn
  have mem : MemLp s 2 μ := by
    refine (memLp_two_iff_integrable_sq
      ((sc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).aestronglyMeasurable).2 ?_
    exact ((sc.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨⟨hu,hu0,hu1,MemLp.ae_eq hdu mem⟩, ?_⟩
  rintro v ⟨hv,hv0,hv1,_⟩
  have neg : (fun x => deriv s x * v x) =ᵐ[μ] (fun x => -(f x * v x)) := by
    filter_upwards [hds] with x hx using by rw [hx, neg_mul]
  have work := hs.intervalIntegrable_deriv.mul_continuousOn hv.continuousOn
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp work
  have g : Integrable (fun x => deriv s x * v x) μ := hi.mono_set Ioo_subset_Icc_self
  refine ⟨?_, ?_⟩
  · exact (g.congr neg).neg.congr (Eventually.of_forall (fun x => neg_neg (f x * v x)))
  · have eq := hs.integral_mul_deriv_eq_deriv_mul hv
    rw [integral_open, integral_open, hv0, hv1, integral_congr_ae neg, integral_neg] at eq
    refine (integral_congr_ae ?_).trans (show (∫ x, s x * deriv v x ∂μ) = _ by simpa using eq)
    filter_upwards [hdu] with x hx using by rw [hx]

/-- The classical boundary-value problem of the reading, with endpoint
derivatives taken from within the interval. -/
theorem classical_minimum (hu : ContDiffOn ℝ 2 u (Icc 0 1))
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (he : ∀ x ∈ Ioo (0:ℝ) 1, -deriv (deriv u) x = f x) :
    u ∈ H01 ∧ IsMinOn (energy f) H01 u := by
  let s := derivWithin u (Icc 0 1)
  have hs : ContDiffOn ℝ 1 s (Icc 0 1) := hu.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have eq (x) (hx : x ∈ Ioo (0:ℝ) 1) : s x = deriv u x :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  apply weak_minimum
  refine weak_of_slope (s := s) ?_ hu0 hu1 ?_ ?_ ?_
  · apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le zero_le_one]
    exact hu.of_le (by norm_num)
  · apply ContDiffOn.absolutelyContinuousOnInterval
    rwa [uIcc_of_le zero_le_one]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx using eq x hx
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have hs' : s =ᶠ[𝓝 x] deriv u := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using eq y hy
    exact hs'.deriv_eq.trans (by rw [← he x hx, neg_neg])

theorem certificate :
    (∀ f u, WeakSolution f u → u ∈ H01 ∧ IsMinOn (energy f) H01 u) ∧
    (∀ (f u : ℝ → ℝ), ContDiffOn ℝ 2 u (Icc 0 1) → u 0 = 0 → u 1 = 0 →
      (∀ x ∈ Ioo (0:ℝ) 1, -deriv (deriv u) x = f x) →
      u ∈ H01 ∧ IsMinOn (energy f) H01 u) :=
  ⟨fun _ _ => weak_minimum, fun _ _ => classical_minimum⟩

end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Energy


import Mathlib
import Arche.Lessons.ComplexAnalysis.Residue

open Set Metric Filter Complex Real
open scoped Topology
noncomputable section
namespace Arche.Lessons.ComplexAnalysis.Argument

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

def zeros (f : ℂ → ℂ) (K : Set ℂ) := {z ∈ K | f z = 0}

open Classical in
def count (f : ℂ → ℂ) (K : Set ℂ) : ℕ :=
  if h : (zeros f K).Finite then ∑ a ∈ h.toFinset, analyticOrderNatAt f a else 0

lemma finiteZeros (hr : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ sphere c R, f z ≠ 0) : (zeros f (closedBall c R)).Finite := by
  by_contra h
  obtain ⟨a, ha, hp⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    (isCompact_closedBall c R) (fun _ hz => hz.1)
  have he := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_closedBall c R).isPreconnected ha
    ((accPt_iff_frequently_nhdsNE.mp hp).mono fun _ hz => hz.2)
  have hw := circleMap_mem_sphere c hr 0
  exact hn _ hw (he (sphere_subset_closedBall hw))

lemma localQuotient {a : ℂ} (ha : AnalyticAt ℂ f a) (ht : analyticOrderAt f a ≠ ⊤) :
    ∃ H : ℂ → ℂ, DifferentiableAt ℂ H a ∧
      ∀ᶠ z in 𝓝[≠] a, deriv f z / f z =
        (analyticOrderNatAt f a : ℂ) * (z-a)⁻¹ + H z := by
  let m := analyticOrderNatAt f a
  obtain ⟨g,hg,hne,he⟩ := (ha.analyticOrderNatAt_eq_iff ht).mp (rfl : analyticOrderNatAt f a = m)
  refine ⟨fun z => deriv g z / g z, hg.deriv.differentiableAt.div hg.differentiableAt hne, ?_⟩
  simp only [smul_eq_mul] at he
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_eventually_nhds.mpr he),
    nhdsWithin_le_nhds hg.eventually_analyticAt,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hne)] with z hz e d ng
  have za := sub_ne_zero.mpr (show z ≠ a from hz)
  have eq : f =ᶠ[𝓝 z] fun w => (w-a)^m * g w := e
  have df := ((((hasDerivAt_id' z).sub_const a).pow m).mul d.differentiableAt.hasDerivAt).congr_of_eventuallyEq eq
  rw [df.deriv, eq.eq_of_nhds]
  change _ = (m : ℂ) * (z-a)⁻¹ + _
  simp only [Pi.pow_apply]
  cases m with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp

/-- ana.complex.argument.proof. The finite zero set and its multiplicity sum. -/
theorem argument (hr : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ sphere c R, f z ≠ 0) :
    (zeros f (closedBall c R)).Finite ∧
    (count f (closedBall c R) : ℂ) = 1 / (2 * π * I) * ∮ z in C(c,R), deriv f z / f z := by
  classical
  have fin := finiteZeros hr hf hn
  refine ⟨fin, ?_⟩
  let s := fin.toFinset
  have mem (a : ℂ) : a ∈ s ↔ a ∈ closedBall c R ∧ f a = 0 := fin.mem_toFinset
  have inside : ∀ a ∈ s, a ∈ ball c R := by
    intro a h
    obtain ⟨ha,e⟩ := (mem a).mp h
    exact lt_of_le_of_ne (mem_closedBall.mp ha) fun he => hn a (mem_sphere.mpr he) e
  have loc : ∀ a ∈ s, ∃ H : ℂ → ℂ, DifferentiableAt ℂ H a ∧
      ∀ᶠ z in 𝓝[≠] a, deriv f z / f z =
        (analyticOrderNatAt f a : ℂ) * (z-a)⁻¹ + H z := by
    intro a h
    have ha := ((mem a).mp h).1
    apply localQuotient (hf a ha)
    intro top
    have eq := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall c R).isPreconnected ha (analyticOrderAt_eq_top.mp top)
    have hw := circleMap_mem_sphere c hr 0
    exact hn _ hw (eq (sphere_subset_closedBall hw))
  choose! H hH using loc
  have res := Residue.residue (f := fun z => deriv f z / f z) hr inside (by
    intro z hz h
    exact (hf z hz).deriv.differentiableAt.div (hf z hz).differentiableAt
      (fun e => h ((mem z).mpr ⟨hz,e⟩))) (fun _ => 0)
    (fun a _ => (analyticOrderNatAt f a : ℂ)) H (by simpa [Residue.part] using hH)
  rw [res, count, dite_eq_left fin]
  push_cast
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hpi, one_mul]


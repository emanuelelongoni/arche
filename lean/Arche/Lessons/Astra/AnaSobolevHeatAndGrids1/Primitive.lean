import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Negative
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Opened
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.ReflectDisc
import TauCeti.Analysis.Complex.Laurent.Expansion
import Mathlib.Analysis.Complex.Convex

/-! Step 2. Remove the singularity in the complex gradient and take a primitive. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Primitive

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared Frames Sides Sector Corner Opened ReflectDisc Negative Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Conformal
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000
open InnerProductSpace TauCeti


variable {R : ℝ} {w : ℂ → ℝ}

/-- The Laurent series has no negative powers. -/
lemma remove_point {f : ℂ → ℂ} (p : 0 < R)
    (a : AnalyticOnNhd ℂ f (disc R)) (h : IntegrableOn (fun z => ‖f z‖ ^ 2) (disc R)) :
    ∃ g, AnalyticOnNhd ℂ g (ball (0 : ℂ) R) ∧ EqOn g f (disc R) := by
  have d : DifferentiableOn ℂ f (eball 0 (ENNReal.ofReal R) \ closedBall 0 0) := by
    rw [eball_ofReal, closedBall_zero]
    exact a.differentiableOn
  have l := d.hasLaurentSeriesOnAnnulus le_rfl (half_pos p)
    ((ENNReal.ofReal_lt_ofReal_iff p).mpr (half_lt_self p))
  have an := l.analyticOnNhd_update_of_neg_eq_zero (fun k =>
    vanishes p a.continuousOn h k fun r hr =>
      l.circleLaurentCoeff_eq hr.1 ((ENNReal.ofReal_lt_ofReal_iff p).mpr hr.2) _)
  rw [eball_ofReal] at an
  exact ⟨_, an, fun z hz => Function.update_of_ne (show z ≠ 0 from hz.2) _ _⟩

lemma convex_half (R : ℝ) : Convex ℝ (half R) := by
  have e : half R = ball 0 R ∩ {z : ℂ | 0 < z.re} := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1.1,hz.2⟩
    · exact fun hz => ⟨⟨hz.1,fun h => by
        have h' : z = 0 := h
        have := hz.2
        simp [h'] at this⟩,hz.2⟩
  rw [e]
  exact (convex_ball _ _).inter (convex_halfSpace_re_gt _)

lemma nonempty_half (p : 0 < R) : (half R).Nonempty := by
  refine ⟨((R/2 : ℝ) : ℂ),⟨mem_ball_zero_iff.mpr ?_,?_⟩,?_⟩
  · simpa [abs_of_pos p] using half_lt_self p
  · exact Complex.ofReal_ne_zero.mpr (half_pos p).ne'
  · exact half_pos p

lemma real_part_diff {Φ : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ Φ z) (v : ℂ) :
    fderiv ℝ (fun y => (Φ y).re) z v = (deriv Φ z * v).re := by
  change fderiv ℝ (Complex.reCLM ∘ Φ) z v = _
  rw [Complex.reCLM.fderiv_comp_left (h.restrictScalars ℝ),
    ContinuousLinearMap.comp_apply, real_diff h]
  rfl

lemma primitive (p : 0 < R) (h : HarmonicOnNhd w (disc R))
    (i : IntegrableOn (fun z => ‖γ w z‖ ^ 2) (disc R)) :
    ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (ball (0 : ℂ) R) ∧ EqOn w (fun z => (Φ z).re) (half R) := by
  obtain ⟨g, hg, e⟩ := remove_point (f := γ w) p
    (fun z hz => HarmonicAt.analyticAt_complex_partial (h z hz)) i
  obtain ⟨z,hz⟩ := nonempty_half p
  obtain ⟨Φ, val, der⟩ := hg.differentiableOn.isExactOn_ball.with_val_at z (w z)
  have f : AnalyticOnNhd ℂ Φ (ball (0 : ℂ) R) :=
    DifferentiableOn.analyticOnNhd (fun x hx =>
      (der x hx).differentiableAt.differentiableWithinAt) isOpen_ball
  have d (x) (hx : x ∈ half R) := (h x hx.1).1.differentiableAt two_ne_zero
  have q (x) (hx : x ∈ half R) := (der x hx.1.1).differentiableAt
  have m (x) (hx : x ∈ half R) : DifferentiableAt ℝ (fun y => (Φ y).re) x :=
    Complex.reCLM.differentiableAt.comp x ((q x hx).restrictScalars ℝ)
  refine ⟨Φ,f,(convex_half R).eqOn_of_fderivWithin_eq (𝕜 := ℝ)
    (fun x hx => (d x hx).differentiableWithinAt) (fun x hx => (m x hx).differentiableWithinAt)
    (half_open _).uniqueDiffOn ?_ hz ?_⟩
  · intro x hx
    rw [fderivWithin_eq_fderiv ((half_open _).uniqueDiffWithinAt hx) (d x hx),
      fderivWithin_eq_fderiv ((half_open _).uniqueDiffWithinAt hx) (m x hx)]
    apply ContinuousLinearMap.ext
    intro v
    rw [real_part_diff (q x hx), (der x hx.1.1).deriv, e hx.1, along]
  · simp [val]

variable {U : Set Plane} {P : Polygon U} {F u : Scalar} {v : Plane}

theorem representation (q : Chart P F v) (h : ClassicalSolution.ClassicalData U F u)
    (b : SideData P u) :
    ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (ball (0 : ℂ) (q.R ^ q.α)) ∧
      EqOn (u ∘ frame v q.e) (fun z => (Φ (power q.α z)).re) (wedge q.α q.R) := by
  have a := reflect_harm (q.w_cont h b) (fun _ hz => w_harm q h hz)
    (fun _ hz he => q.w_zero u hz he)
  have e := reflect_energy (finite_energy q h).1
  obtain ⟨Φ, f, s⟩ := primitive (Real.rpow_pos_of_pos q.radius _) a e
  refine ⟨Φ, f, fun z hz => ?_⟩
  have t := widen q.angle hz
  have m := s t
  rw [(agrees (q.w u) t.2).eq_of_nhds] at m
  simpa only [Chart.w, Chart.localU, Function.comp_apply, before q.angle hz.1,
    indicator_of_mem (q.within_sector hz)] using m

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Primitive

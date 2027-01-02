import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Sides
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Sector

/-! Step 2. A small sector free of other vertices and of the support of the load. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Corner

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Frames Sides Sector
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


open InnerProductSpace

variable {U : Set Plane} {P : Polygon U} {F u : Scalar} {v x : Plane}

lemma zero_continuous (s : Smooth U u) (b : SideData P u) (hx : x ∉ P.vertices) :
    ContinuousAt (U.indicator u) x := by
  by_cases h : x ∈ U
  · exact (s x h).continuousAt.congr (Cutoff.indicator_inside P.isOpen u h).symm
  have z : U.indicator u x = 0 := indicator_of_notMem h _
  rw [ContinuousAt, z]
  by_cases c : x ∈ closure U
  · have f : x ∈ frontier U := P.isOpen.frontier_eq.symm ▸ (show x ∈ closure U \ U from ⟨c,h⟩)
    obtain ⟨i,hi,_⟩ := P.edge x f hx
    obtain ⟨r,w,hr,d,e,a,_⟩ := b x f hx i hi
    have t : Tendsto w (𝓝 x) (𝓝 0) := by
      have l := (d x (mem_ball_self hr)).continuousAt
      rw [ContinuousAt, a _ (mem_ball_self hr) hi] at l
      exact l
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp t)
    filter_upwards [ball_mem_nhds x hr] with y hy
    by_cases m : y ∈ U
    · rw [indicator_of_mem m, e (show y ∈ ball x r ∩ U from ⟨hy,m⟩)]
    · simp [m]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds c] with y hy
    exact (indicator_of_notMem (fun m => hy (subset_closure m)) u).symm

structure Chart (P : Polygon U) (F : Scalar) (v : Plane) where
  e : ℂ ≃ₗᵢ[ℝ] Plane
  α : ℝ
  R : ℝ
  angle : 1 < α
  radius : 0 < R
  mem : ∀ z ∈ ball (0 : ℂ) R, frame v e z ∈ U ↔ z ∈ sector α
  free : ∀ z ∈ ball (0 : ℂ) R, F (frame v e z) = 0
  alone : ∀ z ∈ disc R, frame v e z ∉ P.vertices

lemma chart_exists (t : IsTest U F) (hv : v ∈ P.vertices) :
    Nonempty (Chart P F v) := by
  obtain ⟨e,α,R,a,r,h⟩ := P.corner v hv
  have c := (P.vertices.erase v).finite_toSet.isClosed
  have d : ∀ᶠ y in 𝓝 v, y ∉ P.vertices.erase v :=
    c.isOpen_compl.mem_nhds (by simp)
  have f : Tendsto (frame v e) (𝓝 0) (𝓝 v) := by
    simpa [ContinuousAt, frame] using ((frame_smooth v e).continuous.continuousAt (x := 0))
  obtain ⟨ρ,p,g⟩ := Metric.eventually_nhds_iff.mp
    (f.eventually ((away_load P.isOpen t (P.boundary _ hv)).and d))
  refine ⟨⟨e,α,min R ρ,a,lt_min r p,fun z hz =>
    h z ((mem_ball_zero_iff.mp hz).trans_le (min_le_left _ _)),
    fun z hz => (g ((mem_ball.mp hz).trans_le (min_le_right _ _))).1, ?_⟩⟩
  intro z hz w
  have n : frame v e z ≠ v := by
    simpa [frame] using (show z ≠ 0 from hz.2)
  exact (g ((mem_ball.mp hz.1).trans_le (min_le_right _ _))).2 (Finset.mem_erase.mpr ⟨n,w⟩)

namespace Chart

variable (q : Chart P F v)

def localU (u : Scalar) := U.indicator u ∘ frame v q.e
def w (u : Scalar) := q.localU u ∘ power q.α⁻¹

lemma disc_back {z : ℂ} (hz : z ∈ disc (q.R ^ q.α)) :
    power q.α⁻¹ z ∈ disc q.R :=
  ⟨narrow_rad q.angle q.radius hz, pow_nz _ hz.2⟩

lemma w_cont (h : ClassicalData U F u) (b : SideData P u) :
    ContinuousOn (q.w u) (halfCl (q.R ^ q.α)) := by
  intro z hz
  have a := zero_continuous h.smooth b (q.alone _ (q.disc_back hz.1))
  have c := (pow_analytic (half_slit hz) q.α⁻¹).continuousAt
  have d := ((frame_smooth v q.e).continuous.continuousAt (x := power q.α⁻¹ z)).comp c
  exact (ContinuousAt.comp (f := frame v q.e ∘ power q.α⁻¹) (g := U.indicator u) a d).continuousWithinAt

lemma w_zero (u : Scalar) {z : ℂ} (hz : z ∈ disc (q.R ^ q.α)) (h : z.re = 0) :
    q.w u z = 0 := by
  apply indicator_of_notMem
  rw [q.mem _ (q.disc_back hz).1, narrow_iff q.angle
    (show z ∈ halfCl (q.R ^ q.α) from ⟨hz,h.ge⟩), h]
  exact lt_irrefl _

lemma within_sector {z : ℂ} (hz : z ∈ wedge q.α q.R) : frame v q.e z ∈ U :=
  (q.mem _ hz.2).mpr hz.1

lemma local_harm (h : ClassicalData U F u) {z : ℂ} (hz : z ∈ wedge q.α q.R) :
    HarmonicAt (q.localU u) z := by
  have hz' := q.within_sector hz
  apply frame_harm Complex.orthonormalBasisOneI
  refine (harmonicAt_congr_nhds (Cutoff.indicator_inside P.isOpen _ hz')).mpr ?_
  refine ⟨(h.smooth _ hz').of_le (by simp), ?_⟩
  have hf : F =ᶠ[𝓝 (frame v q.e z)] 0 := by
    have a : ∀ᶠ x in 𝓝 (frame v q.e z), x ∈ ball v q.R := by
      apply isOpen_ball.mem_nhds
      simpa [frame, dist_eq_norm] using (mem_ball_zero_iff.mp hz.2)
    filter_upwards [a] with x hx
    let y := q.e.symm (x - v)
    have hy : frame v q.e y = x := by simp [y, frame]
    rw [← hy]
    exact q.free _ (mem_ball_zero_iff.mpr (by simpa [y, ← dist_eq_norm] using mem_ball.mp hx))
  filter_upwards [hf, P.isOpen.mem_nhds hz'] with x hx m
  rw [← lap_eq ((h.smooth _ m).of_le (by simp)), h.pde _ m, hx]
  simp

end Chart

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Corner
